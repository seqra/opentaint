# PJ + PR: a STAR added fact above a demand entry

> The compact landing spec is `spec/summary-application.md` (10 Dec 2026). This file keeps the full derivation, the
> examples with their reasons, and the open items.

Status: SPEC, 8 Dec 2026, branch `saloed/bidirectional`. A new work on top of `spec/any-kinds.md` round 43 (the
head); it does not change any-kinds.md (D-P2). No engine change. This spec drops two rules of the head, EA1
(any-kinds.md §4.4) and IA1-IA4 (§5.2), and adds PJ (C2) and PR (the read). Design, traces and the check of the ideas
of `demand-idea.md`: `docs/design/ea1-alternative-caller-side-20261208.md` (rev 2). Lean: `spec/lean/ApSpec/PjPr.lean`
(namespace `ApSpec.PjPr`, on top of `ApSpec.AnyKindsEmission`; 36 theorems) and `spec/lean/ApSpec/PjPrOps.lean`
(namespace `ApSpec.PjPrOps`, on top of `ApSpec.AnyKindsOpsExamples`; 31 theorems on the executable operations and 50
example checks) and `spec/lean/ApSpec/SappExamples.lean` (the table of §3.7, 67 checks); `lake build` passes; axioms: `propext`, `Quot.sound` only (§12). Rev 2 (8 Dec): the user answers
(§11); PJ-S has the TAINT start only (§2.2); PR also binds the target rows of a PJ start (§3.1, HC13); the D-E2
analysis with the examples X1-X5 and the hidden change HC14 (§3.4). Rev 3 (8 Dec): D-P1 (a); the user review of X1-X3
and the store laws LJ5, HS2 (§3.4.1, §3.4.3). Rev 4 (8 Dec): the full algorithm of the summary application at a call
with PR (§3.5). Rev 5 (9 Dec): the decision rule for every summary source, from a census, ablation arms, tests written
first, a review and a gate (§3.6); K8 in the role form, and the test T1 that shows a route needs the C4b read at the
head (§3.4.2, §3.5, §8); the examples table of the summary application, CURRENT against NEW, pinned in Lean (§3.7).

Requirements:

* User: an alternative to EA1 that closes the EAE1 gap without the cons of EA1 (`demand-idea.md` I: the code is
  analyzed again where no demand progress is possible).
* R1-R6 of the design note (§10.1 there): R1 keep the route (a caller row at the call, and the callee demand for the
  entry region in the next run); R2 no analysis of the added fact outside the entry region; R3 no pair exit wider than
  the entry; R4 no start that repeats with no demand progress; R5 no store over more than one barrier, no new end rule;
  R6 the caller demand is not wider than at the head.
* any-kinds.md: the maximal sound kind (R3-4), no new flags, every source/sink pair is kept (a route of a kept pair can
  go), no unverified change of confirmed or provisional results (the gate of §10).

In short: when a STAR added fact `x.q.*/E` lies strictly above a demand entry `x.p`, PJ gives the callee the start that
C2 gives now at the entry for the part of the added fact inside the entry: `x.p.$` at an `[ro-any]`, STAR or `$`
entry, `x.p.*/∅` at a `[wo-any]` or `[rw-any]` entry. PR lets the caller leaf read the rows and the target rows of
that start from above, as its MAY form `x.q.[ro-any]` D reads them now. For a row this is the read of a saved opposite
record: the same fact, the layer D and the kind (PROVED, `pr_eq_may_form`). A target row binds only as D: a demand
target gives demand, a sink gives no report from above (PROVED, `target_pr_demand_only`). Each PJ start is a CURRENT C5
image inside its entry, so C5, the pair lookup and the hand-off are CURRENT again: no IA rule, the restriction is an
intersection (F70), and the NZ5c budget is `min(L, depth(p) + 1)`.

## Notation

The Notation of any-kinds.md applies. The terms below are new or used in a narrower sense.

| Name | Meaning |
| --- | --- |
| `x.q`, `x.p` | the path of the added fact and the path of the demand entry, after the call maps the base to the callee formal |
| above | `x.q` is above `x.p` when `q` is a strict prefix of `p`; `first(p after q)` is the first accessor of `p` after `q` |
| added fact `a` | `x.q.*(markA)/E`, a STAR added fact (the only tail that PJ reads) |
| entry `e` | `x.p.tail(markE)`, a demand entry of the callee; `tail` is `[ro-any]`, `[wo-any]`, `[rw-any]`, `*/demandExcl` or `$` |
| PJ condition | `pjApplies(e, a)`: the EA1 condition of round 43 (§2.1) |
| projection | `project(e, a) = x.p.*(markA)/∅`: the locations of `a` inside `region(x.p)` |
| PJ start | a start that C2 gives by PJ: the at-entry cell of the projection (§2) |
| PJ link | a pair (caller leaf, PJ start) that C2 made at one call for one entry; PR reads the rows and the target rows of a PJ start only on its link |
| target row | a summary row whose conclusion is a target: a sink (`NormalTarget`, F) or a `DemandTarget` (for example a source hit in B); `applyTarget` binds it to the caller premise |
| MAY form | `mayForm(a) = x.q.[ro-any](markA)/∅` D: the MAY fact that `a` gives on a read below it (TR1, `promotion_ro`) |
| EA1 start | the round-43 start `x.q.*(boundMark)/∅` (DROPPED) |
| carrier | the start inside the entry of the carrier arm of the design note: it equals the PJ start (§2.3) |
| N1, N2, N3 | what the next run needs from the call: a callee pair, a callee record, a caller pair (design note §5.1) |

| Label | Meaning |
| --- | --- |
| CURRENT / CHANGED / NEW | as any-kinds.md |
| DROPPED | a round-43 rule that this round removes |
| r43 | the value of the head (any-kinds.md round 43: EA1 + IA1-IA4) |
| PROVED / VECTOR / VERIFIED / MEASURED / INFERENCE / OPEN | as any-kinds.md; MEASURED (carrier) is a count on `proto/ea1-alt-carrier-20261208`, whose second start is the PJ start |

How to read the example tables: as any-kinds.md. The fields are words (`f`, `g`, `h`, `k`, `n`); the engine prints
numbers (design note §4). In the call examples `y` is the formal of the callee `m`, `ret` its result, `a` the formal of
the caller `k`, and `r` the local of `k` that gets the result of the call.

# Part A. The scope

## 1. Semantic scope

Blurb: this section states the major changes, the behavior that must stay, the invariants and proofs that each change
touches, and the check for hidden changes (`spec/proof-guide.md`). The user selected PJ + PR (design note D-E1 (a))
and answered D-E3, D-E4, D-E5, D-E6 and D-P1 with (a). D-E2 is OPEN: §3.4 compares the options with the examples X1-X5.

### 1.1 Major changes

| # | Change | r43 (the head) | NEW | Invariants and proofs it touches |
| --- | --- | --- | --- | --- |
| MC1 | DROPPED: EA1 (C2, any-kinds.md §4.4; cells EA1a-EA1h) | the start `x.q.*(boundMark)/∅` above the entry; one start for every entry below; the exclusion `E` goes | none from this rule | C2K (the EA1 cell of `c2_contract_new` → `c2_contract_pj`); DK3 (`ea1_current_none` → `pj_current_none`, `pj_covered_by_current`); RD1 (`emit_new_readable` → `emit_pj_readable`); PO-E2-4 (`ea1_covers_taint_star` → `pj_covers_taint_star`, §4.3); EA-S1..S5 → PJ-S1..S6 |
| MC2 | DROPPED: IA1-IA4 (C5 and the hand-off, §5.2) | `aboveImage` in `canStoreInitial` (IA1); the premise `x.q.*/∅` kept (IA2); `byEntry.around` (IA3); the exit `x.q.*/∅` (IA4) | the CURRENT C5 image (the NF1 part), `lookupPrefixes`, the exit = the PJ start, inside the entry | IM1 (`emit_in_image_new` → `pj_in_image`, `pj_image_cur`, `canStoreInitialPj_cur`); the lookup (`image_new_around` → `pj_lookup`); F70 (`pj_exit_inside`); NZ5c (`budget_mono`, `pj_budget_gt`) |
| MC3 | NEW: PJ (C2) | — | where the EA1 condition holds: the at-entry cell of `project(e, a)` (§2) | C2K (`c2_contract_pj`), R2 (`pj_locs_inside`, `pj_locs_in_ea1`), EM1 (`em1_pj`, `em1_join_pj`), the cell (`pj_cell`, `pj_at_entry_cell`, `emitPj_on`) |
| MC4 | NEW: PR (the read, §2 of any-kinds.md) | a STAR caller leaf above a callee premise reads it only in a saved record read of the other direction (CA13); a target row above the leaf does not bind | also on a PJ link: the rows and the target rows of the PJ start, read as the MAY form `mayForm(c)` reads them (CURRENT read); for a row this is the read of `SAVED_OPPOSITE` (`allowStarInside`; the ABOVE clause of `callKind` and `moveKind`), in the same direction (§3) | the read (one more row source); CA13 elsewhere (`pr_elsewhere_current`, `ca13_unchanged`); the kinds (`pr_eq_may_form`, `pr_kind_eq_may_form`, `pr_call_ro`, `pr_move_ro`); `pr_needed`; the targets (`target_pr_demand_only`, `target_pr_selects`) |

CURRENT versus NEW for each change: §2 (PJ: the cells), §3 (PR: the read and the kinds), §4 (C5 and the hand-off),
§5-§7 (the examples).

### 1.2 What stays

| # | Behavior | Why it stays | Label |
| --- | --- | --- | --- |
| U1 | every C2 cell where the EA1 condition fails: ES1, ES2, ES3, EE1, NF1, CP1, SC1, INV-F$, EX1-EX5 | `emitPj` is `emitNEW` there | PROVED `pj_off`, `emitPj_off` |
| U2 | the read of every (caller leaf, premise) pair that is not a PJ link: CA1-CA20, MV1-MV9, RX1, RX2 | PR adds a row source only on a PJ link | PROVED `pr_elsewhere_current`, `ca13_unchanged`, `ca13_pj` |
| U3 | the code of `satisfyingPart`, `callKind`, `moveKind` and `applyTarget` | PR is the CURRENT read of the MAY form; for a row it equals the ABOVE clause that the `SAVED_OPPOSITE` role has now (`EdgeApplication.kt:323`, `:360`) | PROVED `pr_eq_may_form`; VERIFIED (code read, design note §10.7) |
| U4 | the C5 image | the round-43 image without IA1 is the CURRENT image (the NF1 part of §4) | PROVED `canStoreInitialPj_cur`, `canStoreInitialPj_new` |
| U5 | the hand-off code, the pair kind (§7.3), NZ1-NZ5c | the PJ start is a CURRENT image inside its entry | PROVED `pj_exit_inside`; VERIFIED (code read) |
| U6 | the store and the subsumption (§6: Q-A, Q-B, LJ4, LJ11, SA) | PJ and PR give ordinary rows and facts | INFERENCE |
| U7 | the start layer (`admissionLayer`) | the layer of the PJ start is `admissionLayer(start, project(e, a), layer(a))`, as for every start | PROVED in the cells (§2.2) |
| U8 | the entry trie: the DFS below a STAR added fact (`FrozenDemandTrie.kt:129-133`) | PJ needs the entries below the added fact, as EA1 did | VERIFIED (code read) |
| U9 | Kinds (K.1-K.4), §1, §3 of any-kinds.md | PJ and PR make no new kind; PR gives the kind of the MAY form | PROVED `pr_eq_may_form` |
| U10 | the end test (`NO_DEMAND_EDGE`), the run and field limits | no new store, no kept pair (R5) | VERIFIED (code read) |

### 1.3 The check for hidden changes

| # | Area | Check | Result | Label |
| --- | --- | --- | --- | --- |
| HC1 | layers: the start | a FLOW PJ start is N; a TAINT STAR PJ start is D (DS1); a TAINT `$` PJ start has the layer of the added fact (ES2b). The EA1 start: FLOW N, TAINT D | the same as the CURRENT at-entry cell | PROVED (cells `pja_flow`, `pjb_taint`) |
| HC2 | layers: the caller result | a PR result is D: the result of the MAY form (`above` gives `demand`) | r43 read the EA1 row at its premise. Where that row is N, r43 gives the caller an N fact and PR gives a D fact. In the examples the EA1 rows of the entry part are D (BR7), so no example changes. A D fact over-approximates, so no route goes; the cost is more demand | PROVED `pr_eq_may_form`; INFERENCE: rare; the proto counts it (P-5, §10) |
| HC3 | premise matching | the `SAVED_OPPOSITE` role also sets `record` in `selects` (the `applicablePart` of the region below) | strictly above a premise `applicablePart` selects nothing, so the role changes only `insidePart` (`allowStarInside`) and the ABOVE kind | PROVED `applicable_above`, `inside_above_star`, `pr_eq_may_form` |
| HC4 | premise matching: the link | PR is bound to the PJ link, not to the start. A CURRENT caller at the entry path can share the start (the start key) and reads it with the CURRENT role | a PJ start of an added fact is never a CURRENT start of the same added fact: the CURRENT starts of a STAR added fact lie at or above its path, a PJ start strictly below | INFERENCE (the cells of §4 of any-kinds.md) |
| HC5 | dedup and hashing | no new field in a fact, a start, a row, a pair or a report entry. A PJ start is an ordinary start pattern; the start key dedups it with the same start of another caller. The PJ link is a function of the inputs (`readsPr`: the caller leaf, the premise, the callee entries): no stored bit | no new data-class field; report counts change only by the routes (HC7) | VERIFIED (the Lean definitions); INFERENCE (engine) |
| HC6 | field transfer | the PJ start path is the entry path (the entry passed `fitsBudget`). A PR result has the CURRENT shape of a read from above (`above`, `Reference.kt:308-309`), cut by `limit` as every result. The next run cuts a D conclusion of the PJ start at `depth(p) + 1`, not at `depth(q) + 1` | deeper N rows than r43 where `depth(q) + 1 < L` (M2): CURRENT behavior of F70 | PROVED `concatProd_pr`, `pj_budget_gt`, `m2_c5_handoff` |
| HC7 | source/sink | PJ analyzes only locations of the entry region that the added fact holds; EA1 also analyzed the rest of `region(x.q)` and the excluded fields | a sink or source inside the callee and outside the entry is reached through records (M6, CURRENT). A provisional entry that only the EA1 analysis outside the entry made can go; M4 loses the demand of an overwritten route | PROVED `pj_locs_inside`, `pj_locs_in_ea1`; VECTORS `ea1_outside_entry`, `ea1_drops_exclusion`; reports: the gate (D-E5) |
| HC8 | the kinds | PR gives the kind of the MAY form: `ro` where the leaf exclusion admits `first(p after q)` and the row is `ro` (or a move with no row exclusion); else `rw` | r43 gave `callKind` at the premise: `rw` with a caller exclusion (M4: `rw` → `ro`) | PROVED `pr_kind_eq_may_form`, `m4_pr` |
| HC9 | `cover_above` | any-kinds.md §2.1: "Does not occur: an `ro` record view, so the `cover_above` case of `callKind` has no JVM instance" | PR gives this case JVM instances (PR1, PR2). Its soundness is PROVED (`cover_above`, `call_ro`, `pr_call_ro`); the engine path is MEASURED only for record views (CA3, MV9 not traced) | PROVED; the proto traces it (§10) |
| HC10 | the static base | `legalInitial` is asked for the PJ start at the entry path, not for `x.q` | the TAINT added fact `static.C.*(markT)` D above the TAINT entry `static.C.f.[rw-any](markT)`: r43 none (a TAINT static start at the class alone must be `$`, `RestrictedInitialPolicy.kt:195-198`), PJ the TAINT start `static.C.f.*(markT)/∅` D only. A new start against r43 | PROVED `pj_static`; VERIFIED (code read); D-P1 (a): kept |
| HC11 | PO-E2-4 (§4.2.2) | the FLOW start that covers a TAINT STAR start of a TAINT-only pair is the PJ start at the FLOW entry `e'`, not `e.*/∅` | `covered(T)` holds inside `region(e')` only; the FLOW record or pair at `e'` serves the TAINT `ro` leaves (§4.3) | PROVED `taint_added_flow_cover_pj`, `pj_covers_taint_star` (with the VECTOR part); the rest INFERENCE (B24); MEASURED (carrier) on E2V1 wrapped |
| HC12 | the static carry (SC1) | `c2Pj` applies PJ to the carry entry too | the carry entry is at the path of its own added fact, so the PJ condition fails | VERIFIED (the definition of `carryEntryNew`) |
| HC13 | source/sink: the target rows | a target row of a PJ start (a sink in F, a `DemandTarget` such as a source hit) lies below the caller leaf, so the CURRENT `applyTarget` does not bind it (`RunMethodCallServices.kt:513`). r43 bound the target rows of the EA1 start at the leaf path. The EA1 start reaches a target of the entry part only through a read from above, which gives D (BR7, as in HC2). So r43 bound such a target as D: a `DemandTarget` gave demand, a sink gave no report (`applyTarget` drops a D sink binding, `:518`) | PR binds it as the MAY form does: a `DemandTarget` as D, a sink not at all. That is the r43 binding. The read of `SAVED_OPPOSITE` would bind it in the layer of the leaf, so an N STAR leaf would report a sink that r43 does not report (an unverified result change); the MAY form avoids it | PROVED `target_pr_demand_only`, `target_pr_selects`, `pr_target_b`, `pr_target_f` (with the VECTOR of the role form); INFERENCE: r43 binds D (BR7); no example of §5 has a target inside the entry (test M7, §9) |
| HC14 | the direction of the record of the entry region | an N row of a PJ start is a record of the direction of the run of the call | r43 kept that flow in a record that a later run of the same direction reads at the leaf: an EA1 record at the leaf path (an N EA1 row), or the record of the other direction from the re-analysis of the region (a D EA1 row; its view is read from above). With (2) a later run of the same direction, with no entry of the callee below the leaf, reads the PJ record not at all (§3.4 X4, C4a) | PROVED (the reads) `de2_x4`; C4a: OPEN whether a route needs it; C4b: a route needs it at the head (rev 5, T1, §3.6); D-E2 (b) keeps the read |

# Part B. The rules

## 2. PJ: the projected start (C2)

Blurb: a STAR added fact strictly above a demand entry gets no start in CURRENT (G1 of the design note) and the start
`x.q.*/∅` in r43 (EA1). PJ gives it, for each entry below it, the start that C2 gives at the entry to the part of the
added fact inside the entry. PJ acts on the cells of EA1 and on no other cell. Same in F and B.

### 2.1 The rule

```
pjApplies(e = x.p.tail(markE), a = x.q.*(markA)/E) :=                                    -- the EA1 condition of r43
    the guards of emit before the position test: validDemand(e), the same base, markSub(markE, markA),
      the ZERO test, fitsBudget(e) and fitsBudget(a)                                       (EX1, EX3)
  ∧ q is a strict prefix of p ∧ first(p after q) ∉ E ∧ tail ≠ [any-taint]
project(e, a) := x.p.*(markA)/∅                                                            -- the layer of a
emitPJ(e, entryKind, a) :=
  emitNEW(e, entryKind, project(e, a))            if pjApplies(e, a)                       -- the at-entry cell
  emitNEW(e, entryKind, a)                        otherwise                                -- emitNEW without EA1
```

`emitNEW` is the C2 of any-kinds.md §4 without its first case (EA1). `legalInitial` is asked for the PJ start, as for
every start (HC10). The start key dedups a PJ start with the same start of another added fact. One added fact with two
entries below it gets two PJ starts (PJg).

### 2.2 The cells

The PJ start for each entry (`pj_cell`: one start at the entry path, with the entry mark; `pj_at_entry_cell`,
`emitPj_on`: the NEW at-entry cell of the projection):

| Entry | PJ start | The same start as | Lean |
| --- | --- | --- | --- |
| FLOW `x.p.[ro-any]` | `x.p.$` N; NZ1 stores its rows as `x.p.*/∅ → …` | ES1b at the entry; the carrier | `pja_flow`, `m1_c2` |
| FLOW `x.p.[wo-any]`, `x.p.[rw-any]` | `x.p.*/∅` N | the CURRENT cell at equal paths; the carrier | `pja_flow`, `m2_c2` |
| FLOW `x.p.*/demandExcl` | `x.p.$` N | the CURRENT cell at equal paths | `pja_flow` |
| FLOW `x.p.$` | `x.p.$` N; does not occur in a run (INV-F$: a FLOW `$` entry meets only its own `$` leaf) | the CURRENT cell at equal paths | `pja_flow` |
| TAINT `x.p.[ro-any](markT)` | `x.p.$(markT)`, the layer of the added fact | ES2b at the entry | `pjb_taint` |
| TAINT `x.p.[wo-any](markT)`, `x.p.[rw-any](markT)` | `x.p.*(markT)/∅` D | NF1 at equal paths | `pjb_taint` |
| TAINT `x.p.*(markT)/demandExcl`, `x.p.$(markT)` | `x.p.$(markT)`, the layer of the added fact | the CURRENT cell at equal paths | `pjb_taint` |
| `x.p.[any-taint]` | none (the condition fails) | r43 | — |

The rows of the any-kinds.md §4 matrices that change ("Other positions", the added fact above the entry). Cells: CURRENT
→ r43 → NEW.

FLOW demand entries (mark `*`), the added fact `x.*/excl` that admits `first(p)` (the entry path `x.f` in Lean):

| Demand `x.p.[ro-any]` | Demand `x.p.[wo-any]` | Demand `x.p.[rw-any]` | Demand `x.p.*/demandExcl` | Demand `x.p.$` |
| --- | --- | --- | --- | --- |
| none → `x.*/∅` N (EA1a) → **`x.p.$` N** (PJa) | none → `x.*/∅` N → **`x.p.*/∅` N** (PJa) | none → `x.*/∅` N → **`x.p.*/∅` N** (PJa) | none → `x.*/∅` N (EA1c) → **`x.p.$` N** (PJa) | none → `x.*/∅` N (EA1c) → **`x.p.$` N** (PJa; does not occur, INV-F$) |

TAINT demand entries (mark `markT`), the added fact `x.*(markT)/excl` that admits `first(p)`:

| Demand `x.p.[ro-any](markT)` | Demand `x.p.[wo-any](markT)` | Demand `x.p.[rw-any](markT)` | Demand `x.p.*(markT)/demandExcl` | Demand `x.p.$(markT)` |
| --- | --- | --- | --- | --- |
| none → `x.*(markT)/∅` D (EA1b) → **`x.p.$(markT)`, the layer of the added fact** (PJb) | none → `x.*(markT)/∅` D → **`x.p.*(markT)/∅` D** (PJb) | none → `x.*(markT)/∅` D → **`x.p.*(markT)/∅` D** (PJb) | none → `x.*(markT)/∅` D (EA1c) → **`x.p.$(markT)`** (PJb) | none → `x.*(markT)/∅` D (EA1c) → **`x.p.$(markT)`** (PJb) |

The other cells of the "above" rows stay (CURRENT and r43 the same):

| # | Case | CURRENT, r43, NEW | Lean |
| --- | --- | --- | --- |
| PJc | a TAINT STAR added fact above a FLOW entry (EAC7) | CURRENT none; r43 `x.*/∅` N; NEW the FLOW at-entry cell (`x.p.$` N at `[ro-any]`, `x.p.*/∅` N at `[wo-any]`, `[rw-any]`) | `pjc_taint_added_flow_entry` |
| PJd | a `$` added fact above the entry (EA1e) | none | `pjdef_none` |
| PJe | a STAR added fact whose exclusion has `first(p)` (EA1d) | none | `pjdef_none` |
| PJf | a FLOW added fact (mark `*`) at a TAINT entry (EA1f): `markSub` fails | none | `pjdef_none` |
| PJ-O | every cell of the §4 matrices at equal paths and below, and the "above" cells of a MAY or MUST added fact | unchanged | `pj_other_cells_unchanged`, `pj_off` |

Two more cells (they replace EA1g and EA1h):

| # | Case | r43 | NEW | Lean |
| --- | --- | --- | --- | --- |
| PJg | two entries `x.p`, `x.p'` below one added fact `x.*` (M3) | one start `x.*/∅`, bound to the pairs of both entries (IA1, IA3) | one PJ start for each entry | `m3_c2`, `eac_pj` (EAC9) |
| PJh | an entry at `x` and an entry `x.p` below it | the cell at `x` and `x.*/∅` | the cell at `x` and the PJ start at `x.p`; no skip: the rows of both starts meet in the store, and SA decides (D-E3 (a); memory rule "no cover beyond SA") | `pj_h` |
| PJ-S | the static base (HC10): the TAINT added fact `static.C.*(markT)` D above the TAINT entry `static.C.f.[rw-any](markT)` | none: the EA1 start `static.C.*(markT)` fails `legalInitial` (a TAINT static start at the class alone must be `$`) | **`static.C.f.*(markT)/∅` D**, the TAINT start only (the TAINT entry binds the mark `markT`; no FLOW start, NF1) | `pj_static`; D-P1 (a) |

A FLOW added fact above a FLOW static entry is an ordinary PJa cell, not a PJ-S cell: `static.C.*/∅` N above
`static.C.f.[rw-any]` gives r43 `static.C.*/∅` N, NEW `static.C.f.*/∅` N. Both starts are
legal (a FLOW static start has no legality condition), so EA1 and PJ differ there only as in PJa (`pj_static_flow`).

### 2.3 Steps

| # | Step | Content | Label |
| --- | --- | --- | --- |
| PJ-S1 | the start covers the shared locations | the locations of the added fact inside the entry are `x.p·rest`, since `E` admits `first(p after q)`. The projection has the same locations inside `region(x.p)`, and the at-entry cell covers or serves them: C2K holds with the exceptions of any-kinds.md §4 | PROVED `c2_contract_pj` |
| PJ-S2 | only the shared locations | every location of a PJ start lies in the entry region and in the added fact, so in the EA1 start too (R2). EA1 also analyzes `region(x.q)` outside the entry (EA-S3) and the fields that `E` excludes (M4) | PROVED `pj_locs_inside`, `pj_locs_in_ea1`; VECTORS `ea1_outside_entry`, `ea1_drops_exclusion` |
| PJ-S3 | a CURRENT start | the PJ start is the start that CURRENT gives to an added fact at the entry, and to the MAY form `x.q.[any]` above the entry (`emit` `RestrictedInitialPolicy.kt:53-61`; except a FLOW `$` entry, which does not occur, INV-F$). The carrier arm of the design note computes it in that way | PROVED `pj_at_entry_cell`, `emitPj_on`; VERIFIED (code read); MEASURED (carrier) |
| PJ-S4 | the caller reads the rows | through PR (§3); the CURRENT read does not read them | PROVED `emit_pj_readable`; VECTOR `pr_needed` |
| PJ-S5 | the CURRENT loss | without a start the caller reads no row, and the route through the entry goes | VECTOR `c2_contract_current_gap` (any-kinds.md); MEASURED (the no-EA1 arm: M1-M4, E2V1 plain and wrapped lose the finding) |
| PJ-S6 | `$` only at the entry path | ES1 and ES2 give `x.p.$` at the entry, whose rows serve the moved region of `x.p` (ES-S3). A `$` start at `x.q` misses a write below `x.q` that the entry reads (EAV1, §7.3) | VECTOR `ea1_dollar_vector` (any-kinds.md); PROVED `dollar_serves_moved` |

### 2.4 The laws of §4 of any-kinds.md with PJ

| # | Law | Statement with PJ | Lean |
| --- | --- | --- | --- |
| C2K | the C2 contract | as any-kinds.md, with PJ in place of EA1; the same exceptions | `c2_contract_pj` |
| EM1 | the starts grow with the kind | unchanged: every location of a start of an `ro` or `wo` entry lies in a start of the `rw` entry of the same pattern | `em1_pj`, `em1_join_pj` |
| DK3 | no new location without PJ | every location of a NEW start lies in a CURRENT start of the added fact or of its projection at the same entry; PJ gives a start only where CURRENT gives none (DV-A) | `pj_covered_by_current`, `pj_current_none` |
| RD1 | the caller reads its starts | with PR | `emit_pj_readable`; VECTOR `pr_needed` |
| IM1 | C5 admits its starts | every NEW start has the entry mark and is in the C5 image without IA1, which is the CURRENT image; `lookupPrefixes` finds its pairs. The EA1 start is not in it | `pj_in_image`, `pj_image_cur`, `pj_lookup`, `canStoreInitialPj_cur`, `canStoreInitialPj_new`; VECTOR `ea1_not_in_image_pj` |

## 3. PR: the projected read

Blurb: a STAR caller leaf reads only callee premises at or above its path; a deeper premise only in a saved record read
of the other direction (`SAVED_OPPOSITE`, `insidePart` `Summary.kt:128`; any-kinds.md §2, CA13; G2 of the design
note), and `applyTarget` does not bind a target row below it. So the caller does not read a PJ start. PR applies the
rows and the target rows of a PJ start, on its link, as the MAY form of the leaf reads them now. For a row that is the
read that `SAVED_OPPOSITE` has now. The row and the leaf have the same direction, so no view and no reversal take part.
Same in F and B.

### 3.1 The rule

```
PJ link (c, j):  c = x.q.*(markA)/E a STAR caller leaf at a call, e an entry of the callee,
                 pjApplies(e, c) and j ∈ emitPJ(e, entryKind(e), c)
PR:              on a PJ link, read each row and each target row of j with mayForm(c) by the CURRENT read
                   mayForm(c) = x.q.[ro-any](markA)/∅ D
                 every other (caller leaf, start): the CURRENT read of c (CA13)
THE PR LAW:      applyCURRENT(mayForm(c), row) = applySAVED_OPPOSITE(c, row)              -- pr_eq_may_form
                 for a restricted run, a row whose premise path is q·rest with rest ≠ [], and first(rest) ∉ E:
                   selects: insidePart with allowStarInside (Summary.kt:56, :58, :128)
                   the kind: the ABOVE clause of callKind and moveKind (EdgeApplication.kt:323, :360)
THE PR TARGET:   bindCURRENT(mayForm(c), target row of j) = D or none                     -- target_pr_demand_only
                   a DemandTarget binds as D; a sink (NormalTarget) does not bind; the selection is the selection of
                   SAVED_OPPOSITE (target_pr_selects)
```

The PR law says that, for a row, PR is the read of a saved opposite record and the CURRENT read of the MAY form at the
same time: the same results, the layer D, the same kind. For a target row the two reads differ only in the layer:
`applyTarget` takes the layer of the selected leaf, which is D for the MAY form. The rule uses the MAY form, so a PR
binding is always D (HC13). The parts (PROVED in `ApSpec.PjPrOps`):

| # | Part | Content | Lean |
| --- | --- | --- | --- |
| PR-L1 | the selection | the STAR leaf in the `SAVED_OPPOSITE` role and the `[any]` leaf in the CURRENT role are both in `insidePart`; neither is in `applicablePart` or `definiteMustPart` above the premise | `selects_pr`, `applicable_above`, `definite_not_must`, `inside_above_star`, `inside_above_any` |
| PR-L2 | the shape and the layer | `concat` reads only the base, the path and the mark of the leaf above the premise (`above`): the same fact, with `demand`, so the layer D | `concatProd_pr` |
| PR-L3 | the kind | the ABOVE clause gives `ro` for the STAR identity whose exclusion admits `first(rest)` in the `SAVED_OPPOSITE` role, and for `[ro-any]`; the same for each row kind | `callKind_pr`, `relPos_above` |
| PR-L4 | no key rule | the key rule (§2.3) reads only a must leaf | `keyFires_pr` |
| PR-L5 | CA13 | the CURRENT read gives a STAR leaf strictly above a premise no result | `pr_current_none` |
| PR-L6 | the target rows | the MAY form selects a target premise below the leaf where the read of `SAVED_OPPOSITE` selects it; its binding is D, and a sink does not bind | `target_pr_selects`, `target_pr_demand_only` |

### 3.2 Soundness

| # | Step | Content | Label |
| --- | --- | --- | --- |
| PR-S1 | the leaf holds the row instance | a row of a PJ start is a flow of locations of `region(x.p)`. The leaf `x.q.*/E` holds every `x.q·first·rest` with `first ∉ E` (its identity on its instance, K.2), so it is `ro` on that region: its MAY form | PROVED `pr_may_form_ro` (`promotion_ro`) |
| PR-S2 | `ro` of an `ro` row and of a move | the composition of an `ro` row (or a move with no row exclusion) and the leaf is `ro`; a move with a row exclusion is not `ro` | PROVED `pr_call_ro`, `pr_move_ro`; VECTOR `pr_move_excl_vector` |
| PR-S3 | the kind is the kind of the MAY form | `stepKind` of the STAR leaf above the premise equals `stepKind` of `[ro-any]` there; an excluded first accessor gives no read | PROVED `pr_kind_eq_may_form`, `pr_excluded_none` |
| PR-S4 | no aligned flow | the caller premise and the callee premise have different paths, so the result is D, as for every read from above (TR1, BR7, a record view) | PROVED `pr_eq_may_form` (the layer of the MAY form) |
| PR-S5 | no change outside the links | PR reads only the PJ starts of the leaf | PROVED `pr_elsewhere_current`, `ca13_unchanged`; INFERENCE for the engine (HC4) |

### 3.3 Examples (next to CA13)

B run 2 unless the row says otherwise; `r = m(a);` in `k`; the call maps `ret` to `r` and `y` to `a`.

| # | Code | Caller leaf | Callee row (of a PJ start) | CURRENT | r43 (EA1) | NEW (PR) | Why | Lean |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| PR1 | M1: `m1` moves `y.h` into `ret.f` | `r.*/∅` N, above `ret.f` | `ret.f.*/∅ → y.h.*/∅` N (the PJ start `ret.f.$`, re-keyed) | none (no start; CA13) | the EA1 row `ret.*/∅ → y.h.[ro-any]` D, read at the premise: `a.h.[ro-any]` D | `a.h.[ro-any]` D | a move with no row exclusion read from above: `ro` (the ABOVE clause of `moveKind`) | `m1_pr` |
| PR2 | M2: `m2` writes `y.h` below `ret.n` | `r.*/∅` N, above `ret.n` | `ret.n.*/∅ → y.h.[ro-any]` D (the PJ start `ret.n.*/∅`) | none | `a.h.[ro-any]` D | `a.h.[ro-any]` D | an `ro` row read from above (`cover_above`) | `m2_pr` |
| PR3 | M3: two entries | `r.*/∅` N | `ret.f.*/∅ → y.h.*/∅` N and `ret.g.*/∅ → y.k.*/∅` N | none | `a.h.[ro-any]` D and `a.k.[ro-any]` D | the same | one PJ start for each entry | `m3_pr` |
| PR4 | M4: `k4` overwrites `r.g` | `r.*/{g}` N | `ret.f.*/∅ → y.h.*/∅` N; `ret.g` has no PJ start | none | `a.h.[rw-any]` D and `a.k.[rw-any]` D (`{g} ⊄ ∅` at the premise `ret.*/∅`) | `a.h.[ro-any]` D only | `{g}` admits `f`; no row reads `y.k` for this leaf | `m4_pr` |
| PR5 | M5: `k5` overwrites `r.f` | `r.*/{f}` N | (no PJ start: PJe) | none | none | none | `f` is excluded | `pr_kinds`, `m5_c2` |
| PR6 | a TAINT `$` PJ start (ES2b) | `r.*(markT)/∅` D | `ret.f.$(markT) → y.h.$(markT)` N | none | — | `a.h.$(markT)` D | the MAY form `r.[ro-any](markT)` gives the same | `pr_taint_dollar` |
| PR7 | kinds of other rows | `r.*/∅` N | `ret.f.*/∅ → y.h.[wo-any]` D; `→ y.h.[rw-any]` D; the move `ret.f.*/{g} → y.h.*/{g}` N | none | — | `a.h.[rw-any]` D (each) | a `wo` row read from above is not `wo` (`sub_read_not_wo`); an `rw` row claims nothing; a row exclusion (`kill_not_ro`) | `pr_kinds` |
| PR-T1 | B: a `DemandTarget` (for example a source hit) of the PJ start `ret.f.$` | `r.*/∅` N | the target row `ret.f.*/∅ → DemandTarget` | not bound | bound at the EA1 premise | bound as D | the MAY form binds D | `pr_target_b` |
| PR-T2 | F: a sink and a `DemandTarget` of the TAINT PJ start `a.f.$(markT)` | `a.*(markT)/∅` D | `a.f.$(markT) → sink`, `a.f.$(markT) → DemandTarget` | neither binds | bound at the EA1 premise | the `DemandTarget` as D; the sink does not bind (no report from above) | the MAY form is D; the role form would bind the sink as N for an N leaf (VECTOR) | `pr_target_f` |
| CA13 | F, `y = w(x);` | `x.*/∅` N at the entry `a.[rw-any]` | the start `a.r.*/∅` exists (a start of another caller); it is no PJ start of `x.*/∅` | `y.[rw-any]` D from the row of `a.*` | the same | the same: `a.r.*/∅` is not read | CA13 holds | `ca13_pj`, `ca13_unchanged` |

### 3.4 D-E2: the opposite read on every deeper edge (1) against PR on the PJ links (2)

Blurb: the user asked which summary edges (2) leaves out that (1) applies. (1) reads every summary edge whose premise
lies strictly below a STAR caller leaf with the read of `SAVED_OPPOSITE`. (2) is the rule of §3.1. This section lists
where a caller meets summary edges at a call, gives the examples X1-X5 (§3.4.1: the demand, the caller fact, the
summaries that each option applies), sorts the edges in (1) and not in (2) into the classes C1-C4 and T, gives the
options (§3.4.2), and the store laws that decide what a caller leaf is offered (§3.4.3). Same in F and B.

(1) and the MAY form. `pr_eq_may_form` does not use the PJ link: for every row whose premise lies strictly below the
leaf, with a first accessor that the leaf exclusion admits, the read of `SAVED_OPPOSITE` gives the CURRENT result of
the MAY form. So (1) is: a STAR leaf reads every deeper premise as its MAY form `x.q.[ro-any]` D reads it now. (2) is
the same read, only for the premises of the PJ starts of the leaf.

Where a caller leaf meets summary edges at a call (a restricted run; VERIFIED, code read):

| # | Source | When the caller meets it | Premises offered | Read now |
| --- | --- | --- | --- | --- |
| E1 | the rows of the callee in this run | only through a subscription; the caller subscribes only when C2 gave the added fact at least one start (`enterCallees` `RunMethodCallServices.kt:363-366`) | every premise at or below the leaf path, and the `*`-mark or STAR premises above it (`PublicationIndex.candidateMembers`, `lookupExtensions`) | CURRENT |
| E2 | the target rows of the callee in this run | the same subscription (`targetCandidates`; `applyTarget` `:507-522`) | as E1 | CURRENT |
| E3 | the saved records of the same direction (earlier runs) | on every offer, with no start (`replayPersistedSummaries` `PersistedSummaryReplay.kt:23-30`) | premises at, above and below the leaf (`byEntry`: `around`) | `SAVED_DIRECT` |
| E4 | the saved targets (F) | on every offer (`normalTargets.candidates`, `RunMethodCallServices.kt:359-362`) | as E3 | `SAVED_DIRECT` |
| E5 | the views of opposite records | on every offer (`PersistedSummaryReplay.kt:31-41`) | as E3 | `SAVED_OPPOSITE`: (1) and (2) are the same |

Where the starts of a restricted run lie: C2 makes every start from an entry (and the run-2 static carry, and the ZERO
start). A start lies at the entry path (the at-entry cells, the "above" cells of a MAY or MUST added fact, the
companion, EE1) or one field below it (the first field end of an added fact below the entry). A FLOW `$` start is
stored under the STAR premise of its path (NZ1), so it has the premise of the FLOW STAR start of that path
(`de2_nz1_key`). VERIFIED (the cells of any-kinds.md §4, `nz1`).

#### 3.4.1 Examples

Blurb: each example gives the demand (the callee entries of the run), the caller fact, the starts in the callee, the
summaries in the store and the summaries that the caller fact is offered, the summaries that (1) applies and that (2)
applies, the results and the hand-off. `S` is a row of this run, `R` a saved record, `T` a target row. A result is at
the caller base. Every result is VERIFIED by the Lean check in the last row of the table (`ApSpec.PjPrOps.Ex`); the
store rows use the single-leaf models `alignedCovered` (LJ5) and `hzCoversFlow` (HS2) of §3.4.3.

Rev 3 (user review, 8 Dec): the user noted that in X1 S2 after normalization is S1, and that in X2 and X3 S1 subsumes
S2. X2, X3: CONFIRMED in the code (§3.4.3, LJ5): S2 does not reach the caller when S1 is in the store first, so (1) and
(2) differ only in the order S2 before S1. X1: in the code NZ1 re-keys a FLOW pair only, and S2 is TAINT, so S2 stays a
row of its own; the FLOW form of X1 is the user's case (X1 row "Store"). The review also found four more issues, fixed
here: B seeds are never STAR (X1, X2 had `sinkAll(r)`), B seeds are TAINT (X2 had a FLOW seed), the X3 body gives no
entry, and the X5 entry is `$`.

**X1: C1, a TAINT `$` start of another caller (B run 2).**

```java
static Obj m7(Obj y) { Obj ret = new Obj(); ret.f = y.h; return ret; }
static Obj k7(Obj a) { Obj r = m7(a); Obj w = new Obj(); w.f = r; return w; }  // start ret.f.*(T)/∅ D: r.*(T)/∅ D at the call
static void k7b(Obj b) { Obj r2 = m7(b); sink(r2.f); }   // the seed r2.f.$(T): N for a unary sink, D otherwise
```

| Item | Content |
| --- | --- |
| Demand | `m7`: the TAINT entry `ret.f.[rw-any](T)` |
| Caller fact | `k7`: `r.*(T)/∅` D, from the start `ret.f.*(T)/∅` D of `k7` through `w.f = r` (a B seed is never STAR: `targetTree`, `ApOps.kt:175-179`); at the callee base `ret.*(T)/∅` D, strictly above the entry |
| Starts in `m7` | from `k7`: the PJ start `ret.f.*(T)/∅` D. From `k7b`: `ret.f.$(T)` in the layer of the seed (the at-entry cell of a `$` added fact) |
| Store | S1 `ret.f.*(T)/∅ → y.h.*(T)/∅` D and S2 `ret.f.$(T) → y.h.$(T)` are two rows. NZ1 re-keys a FLOW pair only (`normalizeFlowSummary`, `FlowSummaryNormalization.kt:6-16`; `PremiseKey.isFlow` is the mark `*`, `Premise.kt:19`); the FLOW cover takes a TAINT premise only with a STAR or `[any]` tail (`flowInitialForCoverage`, `FlowBackedCoverage.kt:8-14`); any-kinds.md CA19: a TAINT `$` start is not re-keyed. With the mark `*` NZ1 makes the `$` row S1 (`de2_nz1_key`): that is the user's case, and then X1 is not in C1 |
| Offered to `k7` (E1) | S1, S2 |
| (1) applies | S1, S2 |
| (2) applies | S1 (the PJ link) |
| Results | (1): `a.h.[ro-any](T)` D and `a.h.$(T)` D. (2): `a.h.[ro-any](T)` D. CURRENT: none (CA13) |
| Hand-off | (1): two pairs, since an `ro` row removes no coordinate (HS3, LJ8). (2): one pair |
| Route | S2 gives no new route: its result lies at `a.h`, the position of the result of S1 (INFERENCE) |
| Lean | `de2_x1`, `de2_x1_store`; the must start of F: `de2_c1_must` |

**X2: C2, a first-field-end start of another caller (B run 2).**

```java
static Obj m8(Obj y) { Obj ret = new Obj(); ret.f = y.h; return ret; }
static Obj k8(Obj a) { Obj r = m8(a); Obj w = new Obj(); w.f = r; return w; }            // start ret.f.*/∅ N: r.*/∅ N
static Obj k8b(Obj b) { Obj r2 = m8(b); Obj w = new Obj(); w.g = r2.f.g; return w; }     // start ret.g.$ N: r2.f.g.$ N
```

| Item | Content |
| --- | --- |
| Demand | `m8`: the FLOW entry `ret.f.[rw-any]` |
| Caller fact | `k8`: `r.*/∅` N (`ret.*/∅` N), from its start `ret.f.*/∅` N |
| Starts in `m8` | from `k8`: the PJ start `ret.f.*/∅` N. From `k8b` (`ret.f.g.$` N, below the entry): the first-field-end start `ret.f.g.*/∅` N and `ret.f.$` N; NZ1 re-keys the rows of `ret.f.$` to `ret.f.*/∅`, so its row is S1 |
| Store | S1 `ret.f.*/∅ → y.h.*/∅` N covers S2 `ret.f.g.*/∅ → y.h.g.*/∅` N (LJ5). The publication index of the run applies the cover (`RunManager.kt:76-77`, `flowBacked = true`): with S1 in the index, S2 is not published (`FlowBackedSummaries.addPacket`); a later S1 removes a published S2 (`recompact`, `unindexPremise`). `k8b` then reads S1, since its fact `ret.f.g.$` lies inside the premise `ret.f.*/∅` |
| Offered to `k8` (E1) | S1. S2 only in the order S2 before S1: the subscription replays the index (`SubscriptionManager.subscribe` → `replay`) or gets the notice of S2 |
| (1) applies | S1; S2 in the order S2, S1 |
| (2) applies | S1 |
| Results | (1): `a.h.[ro-any]` D; in the order S2, S1 also `a.h.g.[ro-any]` D, which stays after S2 leaves the store. (2): `a.h.[ro-any]` D. CURRENT: none |
| Hand-off | (1) in the order S2, S1: two pairs (Q-B: an `ro` row drops no row of another position). (2): one pair |
| Route | S2 gives no new route: `a.h.[ro-any]` D holds `a.h.g` (INFERENCE). The difference of (1) depends on the order of the publications |
| Lean | `de2_x2`, `de2_x2_store`, `de2_nz1_key` |

**X3: C3, the CA13 class, outside the PJ situation (F run 3).**

```java
static Obj w(Obj a) { Obj ret = a; return ret; }   // the F entry a.[rw-any] comes from a part of w that is not shown
static Obj k9(Obj x) { Obj y = w(x); return y; }    // start x.*/∅ N: x.*/∅ N at the call
static Obj k9b(Obj z) { Obj v = w(z); return v; }   // start z.r.$ N: z.r.$ N at the call
```

| Item | Content |
| --- | --- |
| Demand | `w`: the FLOW entry `a.[rw-any]` (from the hand-off of B run 2) |
| Caller fact | `k9`: `x.*/∅` N; at the callee base `a.*/∅` N, at the entry path, so PJ does not apply |
| Starts in `w` | from `k9`: `a.*/∅` N (the at-entry cell, CURRENT). From `k9b`: `a.r.*/∅` N (the first field end) and `a.$` N, whose row NZ1 re-keys to S1 |
| Store | S1 `a.*/∅ → ret.*/∅` N covers S2 `a.r.*/∅ → ret.r.*/∅` N (LJ5), as in X2 |
| Offered to `k9` (E1) | S1; S2 only in the order S2 before S1 |
| (1) applies | S1 (at the path: CURRENT); S2 from above in the order S2, S1 |
| (2) applies | S1 (CURRENT; CA13 holds) |
| Results | (1): `y.*/∅` N; in the order S2, S1 also `y.r.[ro-any]` D. (2) and CURRENT: `y.*/∅` N |
| Hand-off | (1) in the order S2, S1: `y.r.[ro-any]` D stays and gives a pair. HS2 lets an N STAR leaf cover a D leaf only at its own path with the same tail, below it only a must leaf (`crossLayerRemainingFlow`, `CrossLayerCover.kt:43-62`; ST8) |
| Route | S2 gives no new route: `y.*/∅` N holds `y.r`. (1) adds, in one order, demand at `y.r` where CURRENT and r43 have none (VECTOR) |
| Lean | `de2_x3`, `de2_x3_store` |

**X4: C4a, a same-direction record of a PJ start (M1, B run 4).** The code of M1 (§5.1). In B run 4 `k1` has a start
again (for example a second route through `w`, not shown), and its analysis meets `r.*/∅` N at `r = m1(a)` again.

| Item | Content |
| --- | --- |
| Demand | `m1`: no entry in run 4 (its PJ row of run 2 was N, so it handed off no pair; §5.1) |
| Caller fact | `k1`: `r.*/∅` N (`ret.*/∅` N) |
| Starts in `m1` | none: C2 needs an entry. No subscription, so no PJ link |
| Offered to `k1` | E3: R1 `ret.f.*/∅ → y.h.*/∅` N, the B run-2 record of the PJ start `ret.f.$` (after NZ1). E5: none, since `m1` did not run in F run 3 |
| Store | R1 is the only B record of `m1`; no cover applies. The record store merges the records of a method and direction over all runs in one flow-backed store (`PersistentRecordStore.retain`, `RecordStore.kt:142-146`) |
| (1) applies | R1, from above |
| (2) applies | none: R1 is a record of the same direction; its read (`SAVED_DIRECT`) does not select a premise below the leaf |
| Results | (1): `a.h.[ro-any]` D. (2): none |
| r43 | `m1` ran in F run 3 from the EA1 pair (`y.h.[any]`, `ret.*/∅`) and left the F record `y.h.*/∅ → ret.f.*/∅` N. Its view `ret.f.*/∅ → y.h.*/∅` N (E5) is read from above (`SAVED_OPPOSITE`): `a.h.[ro-any]` D |
| Route | (2) loses a read that r43 has (HC14). OPEN whether a route needs it: no example of §5 runs `k1` in B run 4 |
| Lean | `de2_x4` |

**X4b: C4b, the gap of the head (a variant of X4).** In B run 2 only `k1b` starts `m1`:
`static void k1b(Obj b) { Obj r2 = m1(b); sink(r2.f); }`, the B fact `r2.f.$` N.

| Item | Content |
| --- | --- |
| Demand | run 2: `m1` has the entry `ret.f.[ro-any]`. Run 4: no entry |
| Caller fact | run 4: `k1` meets `r.*/∅` N at `r = m1(a)` for the first time |
| Starts in `m1` | run 2: `ret.f.$` N from `k1b` (the at-entry cell, the same in r43 and NEW). Run 4: none |
| Offered to `k1` (run 4) | E3: R1 `ret.f.*/∅ → y.h.*/∅` N (the record of the start of `k1b`, after NZ1) |
| (1) applies | R1 |
| (2) applies | none |
| Results | (1): `a.h.[ro-any]` D. (2), r43, CURRENT: none (r43 has no EA1 pair here, so no F run 3 and no view) |
| Route | a gap of the head; PJ does not make it, and (1) closes it |
| Lean | `de2_x4b` |

**X5: targets (F run 3).**

```java
static void s(Obj a) { sink(a.f); }      // a unary sink of the value a.f, mark T
static Obj k10(Obj x) { s(x); return x; } // start x.*(T)/∅ N: x.*(T)/∅ N at the call
```

| Item | Content |
| --- | --- |
| Demand | `s`: the TAINT entry `a.f.$(T)`: the B seed `a.f.$(T)` N and its B ZERO row, handed off in run 2 (HS1) |
| Caller fact | `k10`: `x.*(T)/∅` N (`a.*(T)/∅` N) |
| Starts in `s` | the PJ start `a.f.$(T)` N (the at-entry cell: the layer of the added fact). r43: the EA1 start `a.*(T)/∅` D (DS1: a TAINT STAR start is D) |
| Offered to `k10` (E2) | T1 `a.f.$(T) → sink` (a `NormalTarget`) |
| (1) applies | T1 by the role: `applyTarget` takes the layer of the selected leaf, N, so the sink binds |
| (2) applies | T1 by the MAY form: the binding is D, and `applyTarget` drops a D sink binding |
| Results | (1): a report. (2): no report. r43: no report (every fact of the EA1 start is D) |
| Route | (1) gives a report that r43 does not give: an unverified result change. (2) is as r43 (HC13) |
| Lean | `de2_x5`, `pr_target_f` |

#### 3.4.2 What the examples show

| # | Summaries in (1) and not in (2) | Example | Does a route need them? | Against r43 |
| --- | --- | --- | --- | --- |
| C1 | E1, E2: the rows of another TAINT start strictly below the leaf, at the entry of a PJ start: a TAINT `$` start where PJ gives `x.p.*(markT)/∅`; the run-2 start `x.p.*(markT)/∅` below a TAINT STAR entry (EE1) where PJ gives `x.p.$(markT)`; a concrete must start (F). A FLOW `$` start has the PJ premise (NZ1), so it is not in C1 | X1, `de2_c1_must` | no: the result of the PJ row is at the same position (INFERENCE, C2K). (1) adds a D fact and a pair there, in every order | r43 reads none of them |
| C2 | E1, E2: the rows of a first-field-end start below the entry of a PJ start | X2 | no. An aligned N row leaves the store under the PJ row (LJ5), so (1) reads it only when it is published before the PJ row; then (1) adds a D fact and a pair | r43 reads none of them |
| C3 | E1, E2: the rows of a deeper start below an entry at the path of the leaf (CA13 class) | X3 | no. As C2: (1) reads an aligned N row only in the order S2, S1; then it adds a D fact below the N fact, and HS2 keeps it (new demand) | r43 = (2) |
| C4a | E3: a same-direction record of a PJ start (a PJ row that was N), when the callee has no entry below the leaf in the run | X4 | OPEN (no program shows it) | (2) loses a read that r43 has (HC14) |
| C4b | E3: a same-direction record of another start below the leaf, under the same condition | X4b | yes (rev 5): T1 (§3.6) loses a confirmed finding at the head; K8 keeps it | r43 = (2): a gap of the head |
| T | E2, E4: target rows below the leaf, bound by the role | X5 | no; (1) adds reports | (2) = r43 |

Why C4a occurs: PJ analyzes the entry region in the run of the call (B run 2 in M1), so an N row of the region becomes
a record of that direction. r43 analyzed the region either from the EA1 start (an N row is then a record at the path of
the leaf, which `SAVED_DIRECT` reads) or, for a D row, again in the next run of the other direction (a record of the
other direction, whose view E5 reads from above). A later run in the direction of the PJ start reads the PJ record only
through a start (an entry below the leaf) or through (1). In a run of the other direction the view of the PJ record is
read as r43 reads its record (E5), so F run 5 of M1 and M3 is as §5 says. Only an N PJ row gives C4a: a D PJ row hands
off a pair, and the region runs again in the other direction (M2).

The options for D-E2:

| Option | What PR reads | C1, C2 | C3 | C4a | C4b | Targets |
| --- | --- | --- | --- | --- | --- | --- |
| (a) = (2) | the rows and targets of the PJ starts on their links | out (no loss) | as r43 | lost (HC14) | as r43 (not read) | as r43 |
| (b) | (a), and also every same-direction record (E3) strictly below a STAR leaf, as a view is read (rev 5: the role `SAVED_OPPOSITE`; for an admitted record this is the read of the MAY form) | out (no loss) | as r43 for the rows of the run. Records: an aligned N record leaves the record store under the record at the path of the leaf, in every order (§3.4.3); a record that is not covered gives new demand, as E5 gives now for the views | read, as r43 | read (new against r43) | as r43: a saved target (E4) is a sink, and the MAY form binds no sink |
| (c) = (1) | every summary edge strictly below a STAR leaf, by the role `SAVED_OPPOSITE` | C1: a D fact and a pair more; C2: the same in the order S2, S1 (no new route) | new demand in the order S2, S1 (X3) | read | read | new reports (X5) |

Recommendation: (b). It keeps the r43 read of X4 without a link and without a store over the barrier; it treats the
records of the two directions alike (E5 reads the views from above now, E3 does not); and it leaves out the parts of
(1) that give no route but change results (C1-C3 on the rows of the run, which also make the results of (1) depend on
the order of the publications in C2 and C3; the targets). Its cost is more D demand in C4b and for the records that the
record store does not cover, which the gate measures (counter P-6, §10). (a) is the rule of §3.1 as written; with (a)
HC14 stays, and the proto must show that no route needs C4a. D-E2 stays OPEN.

Rev 5: the test T1 (`SummaryApplicationSoundnessTest`, `SummaryApplicationSample.java`, the prefix-return loss of 17
Nov) shows that a route needs C4b at the head: the head ends with no confirmed finding in the broad entries, and K8
keeps it. K8 in the role form passes the gate on OWASP, Stirling-PDF and Conductor (§3.6). So (a) keeps a gap of the
head that a test shows, and the recommendation (b) is stronger. D-E2 stays OPEN for the user.

#### 3.4.3 The store laws and PR

Blurb: two store laws decide what a caller leaf is offered; this section states them in the single-leaf form of the
Lean model and what they mean for (2) and (b).

| # | Law | Code | Model | Where it acts |
| --- | --- | --- | --- | --- |
| LJ5 | the aligned cover: a FLOW STAR row with an N STAR conclusion leaves the store when the N STAR row of a FLOW STAR premise at a prefix path, moved by the shift, gives the same leaf | `removeAlignedFlowCovered`, `specializeNormalFlow` (`AlignedFlowRelations.kt:7-40`); on add (`FlowBackedSummaries.addPacket`) and on a later covering row (`recompact`, `onPremiseRemoved`) | `specializeFlow`, `alignedCovered` | every store with `replaceCovered = true`: the publication index of a run (`RunManager.kt:76-77`), the summaries and port summaries, the record store (one merged store per method and direction over all runs, `RecordStore.kt:142-146`). Not the method edges (`MethodEdges.kt:89`, `:121`) |
| HS2 | the cross-layer cover of the hand-off: an N leaf of the same premise covers a D leaf at its path with the same tail (STAR, `$`) or as a must leaf; below its path only as a must leaf | `crossLayerRemainingFlow` (`CrossLayerCover.kt:43-62`), `RunSummaries.demandEdges` | `hzCoversFlow` | the hand-off of every restricted run |

What follows for PR:

* The order. In the publication index LJ5 removes a covered row, but a subscriber that got the row keeps its results.
  (1) depends on that order (X2, X3); (2) reads only the premises of the PJ starts, so the order of other rows does not
  change it. Records are merged at the barrier, so (b) does not depend on the order.
* A PJ row under the cover (B12). A PJ row can leave the index under the row of another start at a prefix path
  (`de2_pj_row_covered`; a TAINT row also under a FLOW row of its FLOW form: LJ4, LJ11). Then the flow of the PJ row is
  in the covering row, and PR must find it there. The covering start comes from an entry: when that entry is strictly
  below the leaf, the leaf has a PJ start at it, at or above the covering start, which PR reads; when it is at or above
  the leaf, the leaf has its own start at or above its path, which the CURRENT read reads. A D PJ row covers nothing
  (`de2_pj_row_covered`), so the one open case is a covering N row of another caller strictly between the leaf and the
  PJ premise, below a PJ start whose row is D: the D row holds the flow of its region as D (INFERENCE). The proto checks
  it (§10, step 2).


### 3.5 The summary application at a call (the full algorithm)

Blurb: the application of the summaries at one call in a restricted run, NEW, with PR, in the order of the code
(`enterCallees`, `RunMethodCallServices.kt:336-370`). Same in F and B. In short (the user's form): the applicable part
of the records and of the summaries of the run; the views of the opposite records also inside; and PR: the summaries
inside the leaf that the starts of the leaf above the demand entries produced, checked by the intersection.

The parts of a read, for a premise `j` and a caller leaf `c` at the callee base (`selects`, `Summary.kt:56-128`; Lean
`selects`, `applicableLeaf`, `insideLeaf`):

| Part | Where `c` lies | Which leaf reads it | Which read takes it |
| --- | --- | --- | --- |
| applicable | at or below `j`, inside the region of `j` | every leaf | a saved read, run 1, and a premise with the mark `*` or the STAR tail |
| inside, at the path | at the path of `j`, and the region of `c` holds `j` | STAR (exclusions), `[any]`, must, `$` (an `$` premise) | every read |
| inside, from above | strictly above `j`, the exclusion of `c` admits the first accessor below it | `[any]`, must: every read; STAR: only `SAVED_OPPOSITE` (`allowStarInside`) | as said |

The algorithm, for one caller leaf `c` (the added fact at the callee base) at a call of `m`, in a restricted run of the
direction `d`:

```
applyAtCall(c, m):
  -- A1, A2: the saved records, on every offer; no start is needed      (replayPersistedSummaries, PersistedSummaryReplay.kt:22-44)
  A1   for each record R of m, direction d, premise around c (byEntry):  apply(c, R, SAVED_DIRECT)
         -- the applicable part, and the inside part at the path (a STAR c)
  A1'  [D-E2 (b) only, K8] if c is STAR: for each such R with premise strictly below c:  apply(c, R, SAVED_OPPOSITE)
         -- = apply(mayForm(c), R, CURRENT) when E(c) admits the first accessor below c (pr_eq_may_form); else nothing
  A2   for each view V of a record of m of the other direction, output around c (byExit, forEachReversedAt):
         apply(c, V, SAVED_OPPOSITE)
         -- the applicable part, and the inside part, also from above (allowStarInside; the ABOVE clause of the kinds)
  -- A3: the saved targets (F)                                            (RunMethodCallServices.kt:359-362)
  A3   for each saved target T of m around c:  bind(c, T, SAVED_DIRECT)   -- CURRENT for a must premise
  -- A4: C2                                                               (emitRestrictedInitials, :364)
  A4   S := C2(c, entries(m))          -- emitPj: the cells of any-kinds.md §4 with PJ (§2.1) in place of EA1
       if S = ∅: end                     -- no subscription: only A1-A3 apply
       PR(c) := { key(j) | j ∈ S, made by PJ }
             =  { key(atEntry(e, project(e, c))) | e ∈ entries(m), c strictly above e, E(c) admits first(path(e) − path(c)) }
       -- key: the NZ1 key (a FLOW `$` start is stored under its STAR premise)
       start S in m; subscribe (m, c)                                     (:367-369)
  -- A5, A6: the rows and target rows of m in this run: the replay of the index, then every notice (SubscriptionManager)
       offered: the premises at or below the path of c, and above it those with the mark * or the STAR tail (candidateMembers)
  A5   for each offered row r:          apply(c, r, CURRENT)
         -- the applicable part (a premise with the mark * or the STAR tail), and the inside part at the path (CA13)
  A6   for each offered row r with premise(r) ∈ PR(c):  apply(mayForm(c), r, CURRENT)
         -- PR: the inside part from above; for a row = apply(c, r, SAVED_OPPOSITE) (pr_eq_may_form)
  A5t  for each offered target row t:   bind(c, t, CURRENT)
  A6t  for each offered target row t with premise(t) ∈ PR(c):  bind(mayForm(c), t, CURRENT)   -- D only (HC13)

apply(a, r, role):                       -- one leaf and one row (applyRaw, applyNew; EdgeApplication)
  if not selects(a, premise(r), role): no result
  g := concat(a, edge(r))                -- LD1 for a D edge
  B: a ZERO g of a non-ZERO premise is a source discharge: a target, no fact (completeBackwardSource)
  a same-direction must record: a leaf that the CURRENT read does not select is a provisional lane: g is D (nativeRecordLanes)
  an [any] g: the key rule (F, an N must leaf, keyFires) gives [any-taint]/∅ N; else the kind callKind or moveKind(role)
  the call cut: limitNew at the field limit (CT1-CT7); then the callee bases go back to the caller bases

bind(a, t, role):                        -- one leaf and one target row (applyTarget, :504-525)
  in B a NormalTarget does not bind; if not selects(a, premise(t), role): no binding
  the layer: D if the caller layer, the selected leaf or the link is D, else N; a NormalTarget binds only N
```

| # | Source | When | Read | What a STAR leaf `c` reads | Label | Lean |
| --- | --- | --- | --- | --- | --- | --- |
| A1 | same-direction records | every offer | `SAVED_DIRECT` | applicable; inside at the path | CURRENT | `applyAtCall`, `call_record_at_path` |
| A1' | same-direction records strictly below `c` | every offer | `SAVED_OPPOSITE` (as a view); for an admitted record equal to the CURRENT read of `mayForm(c)` | inside, from above; the result is D | NEW only with D-E2 (b) (K8; rev 5: the role form) | `applyAtCallR`, `readRecordR_below`, `readRecordR_excluded`, `applyAtCallR_mem`, `call_x4_role`, `call_excl_role` |
| A2 | views of the opposite records | every offer | `SAVED_OPPOSITE` | applicable; inside, also from above | CURRENT | `call_x4` (the r43 view) |
| A3 | saved targets (F) | every offer | `SAVED_DIRECT` (CURRENT for a must premise) | applicable; inside at the path | CURRENT | `targetFires` |
| A4 | C2 | every offer | — | the starts; the PR links `PR(c)` | NEW: PJ in place of EA1 (§2) | `c2Pj`, `emitPj_on` |
| A5 | rows and target rows of the run | when A4 gives a start | CURRENT | applicable (a premise with the mark `*` or the STAR tail); inside at the path | CURRENT | `readRunRow_off` |
| A6 | PR: rows and target rows of the PJ starts | when A4 gives a start, on the PR links | CURRENT read of `mayForm(c)`; for a row equal to `SAVED_OPPOSITE` | inside, from above; the result is D | NEW (§3.1) | `pr_eq_may_form`, `target_pr_demand_only`, `call_m1` |

"Checked by the intersection" (the user's form). `PR(c)` is a function of `c` and the entries of `m` in the run: the
PJ start of an entry `e` is the at-entry cell of `project(e, c)`, the part of `c` inside `e` (§2.1). No link is stored
(memory rule "no new flags"); the subscription holds `c`, and the entries do not change in a run
(`FrozenDemandTrie`). A row of a PJ start exists only after C5 admitted it: the intersection of the row with the pair
(entry, exit) of its start, CURRENT for a PJ start (§4, F70). So PR reads only rows that the demand checked.

What a STAR leaf does not read: the rows of the run of other starts strictly below it (§3.4 C1-C3: no route needs
them), and, with option (a), the same-direction records strictly below it (C4, HC14). Run 1: no A1-A4 and no A6; the
leaf subscribes at every call and reads every offered row by the CURRENT read of run 1, whose applicable part takes
every premise. A leaf that is not STAR (`[any]`, must) reads the inside part from above in every read already; PJ and PR
need a STAR added fact. A `$` leaf reads the inside part at its path only.

PROVED: `readRunRow_off` (PR adds results only on the PR links), `applyAtCall_no_links` (with no PR link the
application is the CURRENT one: A1, A2, A5), `pr_eq_may_form` (A6 on a row is the read of `SAVED_OPPOSITE`),
`target_pr_demand_only` (A6t binds only D). Checks: `call_m1` (M1: PR gives `a.h.[ro-any]` D, the CURRENT read nothing),
`call_x4` (X4: (a) nothing, (b) `a.h.[ro-any]` D, the r43 view by A2 the same), `call_x3` (X3: CURRENT, (b) adds
nothing), `call_record_at_path` (A1 needs no start). K8 in the role form (rev 5, model `readRecordR`, `applyAtCallR`):
`direct_star_above_none` (the head `SAVED_DIRECT` read gives a STAR leaf nothing from a record strictly below it),
`readRecordR_below` (the role read of an admitted record equals the MAY-form read), `readRecordR_excluded` (the role
read gives nothing when the exclusion of the leaf holds the first accessor below it), `readRecordR_off`,
`applyAtCallR_mem` (the role form adds to `applyAtCall` exactly the MAY-form reads of the admitted records strictly
below a STAR leaf), `applyAtCallR_not_star` (it changes no other leaf). Checks: `call_x4_role` (X4: `a.h.[ro-any]` D, as
`applyAtCallB`), `call_excl_role` (the leaf `r.*/{f}`: the role form gives nothing, `applyAtCallB` gives `a.h.[ro-any]`
D: the MAY-form model of rev 4 lacks the exclusion check), `call_x3_role`, `call_m1_role`, `call_not_star_role`. The model `applyAtCall` takes the rows after the store laws
(§3.4.3) and the C2 output as inputs; the targets are `targetBind` and `targetPr`.

### 3.6 Which summary edge a leaf reads (the decision rule)

Blurb: the answer, per source and position, to the question "does this caller leaf need this summary edge?". It comes
from the summary application campaign (`docs/design/summary-application-strategy-20261208.md` §8, §9): a shadow
census on three projects, ablation arms that skip one class each, tests written first, a review that attacks the rule,
and a gate. Every row is a read of §3.5. Only D3 (K8) is NEW; every skip rule that the campaign tried fails, and the
table says why.

Words: a *saved summary* is a same-direction record, a view of an opposite record, or a saved target; a *run row* is a
row or a target row of this run. The position is that of the premise `j` against the leaf `c`: ABOVE (the region of
`j` holds `c`), AT, or BELOW (`j` strictly below the path of `c`).

| # | Source | Position | Read | Label | Why it is needed (a test or a measured loss without it) |
| --- | --- | --- | --- | --- | --- |
| D1 | saved summary | ABOVE, AT | yes, A1-A3 | CURRENT | without them (arms X2, X3) the suites lose findings (`HistoricalFixedResidual`, `LoopBlockDeepNoLeave`, `LoopMarkOrigin`; `LoopBlockExitBoundaryFinding`, `StaticGroupProtocolHandoff`, ...). The census: records and views give N rows (identities; N where the run gives D) that the run of the call does not give, also when C2 gives the leaf a start |
| D2 | view | BELOW | yes, A2 from above | CURRENT | without it (arm X4) `OrdinaryAlignment` 165, `x4Twice`, `x4TwiceAt` and 14 generated programs lose findings |
| D3 | same-direction record | BELOW a STAR leaf | yes, A1' in the role `SAVED_OPPOSITE` | NEW (K8, D-E2 (b)) | T1: the head loses the finding (0 confirmed); with the read, 1. Also `OrdinaryAlignment` 165 broad. PROVED: the result is the D MAY-form result of an admitted record (`readRecordR_below`, `applyAtCallR_mem`) |
| D4 | same-direction record | BELOW an `[any]` or must leaf | yes, A1 | CURRENT | (the head reads it) |
| D4a | saved target | BELOW | a must leaf binds N; an `[any]` leaf binds D (a `NormalTarget` drops it); a STAR leaf does not bind | CURRENT | the review (F8) |
| D5 | run row | ABOVE, AT | yes, A5 | CURRENT | without the rows of other starts at the path (arm X1a) the key rule test K1 loses its finding: the row of another start carries the flow |
| D6 | run row | BELOW a STAR leaf | only on the PR links, A6 | NEW with PJ | M1 (§5.1); B12 |
| D7 | run row | BELOW a must leaf | yes, A5 | CURRENT | without them (arm X1c) four engine tests (`SappX1cBreakTest` a5, a6, c2, c3) lose the N fact `r1.a.[any-taint]`: the leaf `x.[any-taint]` gets it only from the N STAR row of the start `x.a.*` of another caller; its own start gives D |
| D8 | run row | BELOW an `[any]` leaf | yes, A5 | CURRENT | without them (arm X1cM) the tests `r1`, `r1b` lose `r1.[any](T)` D: at the head an EA1 start lies above its entry, and its row is the only carrier; in B run 2 (EE1, `r3`) the own start of an `[any]` leaf at a STAR entry is `x.p.$`, narrower than the start `x.p.*/{h}` of another caller |
| D9 | saved summary | a repeat of an earlier offer in the run | yes (no memo) | CURRENT | a memo that skips the saved replay of a repeated offer is correct only with the destination in its key (the exit port at a loop boundary: without it `LoopBlockBreakFindingTest` loses its finding). With the key it gives equal results, but on Conductor the loop memo costs +0.7-1.16 GB heap after GC (0.4-4 % loop repeats). The call-only memo passes the gate but gains nothing: the repeated A1-A3 work is 0.32 % of the CPU on Conductor (§3.6.1). So the cheapest rule is no memo |

The principle:

* Saved summaries are the N rows of earlier runs, each restricted to the demand of its run (C5; merged by LJ5; D rows
  are not saved). They serve the demand of the caller after the call, which the run of the call does not serve: so a
  leaf reads a saved summary at every position where the premise region meets the leaf region. Below a STAR leaf the
  read is from above, as a view (`allowStarInside`): the leaf claims no identity below its path (`cover_above`), so the
  result is D. A saved summary is complete only for the exits that an earlier run asked for, so D3 closes the 17 Nov
  loss only for those exits.
* Run rows are restricted to the callee demand of this run, and the starts of the run are not ordered by position: a
  start of another caller can lie above its entry (EA1), be wider than the own start (EE1, run 2), or carry an N claim
  that the own start does not carry (a deeper start of another form). So no rule by position alone can skip a run row,
  except for the STAR leaf, which claims nothing below its path: it reads its own PJ links (D6).
* The repeats are not the cost: a repeated offer gives no new result (the outputs are deduplicated). At loop
  boundaries a memo of the offers costs more memory than it saves; at calls the repeated work is 0.32 % of the CPU on
  Conductor (§3.6.1).

So the minimal sound set is the head set plus D3 (and D6 with PJ). The census shows where the redundant work is: run
rows below a leaf that the leaf does not own (0 uncovered results on three projects) and repeats (7-41 % of the
record and view applications at calls). The tests D7 and D8 show that the first class is needed in some programs, and
no position rule finds the redundant part of it.

#### 3.6.1 The gate of D3 and D9 (MEASURED, one launch per project)

| Rule | Arm | Suites | OWASP | Stirling-PDF | Conductor | Verdict |
| --- | --- | --- | --- | --- | --- | --- |
| D3 | Y1R (every same-direction record read in the role `SAVED_OPPOSITE`; the provisional lanes and the SA cover replays keep their roles) | 3 pins, 0 behavior; T1 recovered | 2,633 equal; time equal; 0 reads | 36 equal; time in the range of two head launches; 605 call and 1,511 loop reads | 7 equal; runs 1-5 731 s (heads 770, 757, 744 s); memory in the head range; 13,634 call and 8,599 loop reads | PASS |
| D9 | R0 (call memo and loop memo with the exit port) | 1 pin, 0 behavior | equal | equal; RSS +300 MB | equal; heap after GC +0.7-1.16 GB in runs 4-6; GC pauses 36 s (others 23-24 s) | FAIL (memory) |
| D9 | R0C (call memo only: a repeated offer skips A1-A3, keeps C2) | 1 pin, 0 behavior | equal; time and memory in the head range | equal; time in the head range; RSS +90 MB | equal; memo 0.34-0.73 million entries (about 45 MB); 8-41 % of the call offers skipped; time in the head range | PASS, no gain: the skipped work is 0.32 % of the CPU (14.4 of 4,489 s, timed by a shadow arm) |

Engine time on Conductor varies by up to 17 % between launches of one build (run 5: 210-292 s), so a time change
below that is not visible with one launch. All A1-A3 work, first offers included, is 1.7 % of the CPU on Conductor,
4.4 % on Stirling-PDF and 0.2 % on OWASP: the reads of saved summaries at calls are not where the time goes.

K8 adds no project result: its gain shows only in the tests. The SA cover sets do not change: a shadow that computes
each cover also in the role `SAVED_OPPOSITE` finds 0 changed sets of 230 on Stirling-PDF. Data:
`sapp-20261208/{census,ablation,review,gate}/README.md`.

### 3.7 Examples of the summary application (the table)

Blurb: one row per caller leaf × summary edge × edge type, with the result of the head (CURRENT) and of this spec
(NEW: PJ + PR + K8 in the role form). Every result is computed and pinned in Lean: `spec/lean/ApSpec/SappExamples.lean`
(namespace `ApSpec.SappExamples`, on top of `ApSpec.PjPrOps`; 67 checks by `decide`; axioms: `propext` only). R10 is
also measured on the engine.

Arms.

* CURRENT: the head (any-kinds.md round 43). C2 with EA1 (`Policy.c2New`); A1 by `SAVED_DIRECT`; A2 by
  `SAVED_OPPOSITE`; A3 the saved targets; A5 the CURRENT read of the run rows when C2 gives the leaf a start. No PR, no
  K8. Lean: `sappCur`, `bindCur`, `run1Cur`.
* NEW: pj-pr.md rev 5. C2 with PJ (`c2Pj`), no EA1; K8 in the role form (`readRecordR`); A2, A3, A5 as CURRENT; A6
  (PR) on the PJ links for rows and target rows. Lean: `sappNew`, `bindNew`, `run1New`.

Conventions. B: `r = m(a)` in `k`; the call maps `ret` to `r` and `y` to `a`; B run 2 unless the row says otherwise.
F: `y = w(x)`; the call maps `a` to `x` and `ret` to `y`; F run 3. The caller leaf is written at the caller base, the
summary edge at the callee base, the result at the caller base. A target row binds the caller premise: its result is
the binding layer, and the leaf is written at the callee base. Position is the premise `j` against the leaf `c`: AT;
ABOVE (`c` lies at or below `j`, so the region of `j` holds `c`); BELOW (`j` lies strictly below the path of `c`);
APART. Start: the starts of the leaf at the callee, computed by the C2 function of each arm on the callee entries the
row gives (CURRENT / NEW); "none (no entry)" for records, views and saved targets (A1-A3 need no start). "none" in a
result: no fact or no binding. Each Lean cell names the checks `sapp_<id>_cur` and `sapp_<id>_new`.

| # | Caller leaf c | Summary edge | Edge type | Position | Start (CURRENT / NEW) | CURRENT result | NEW result | Why | Lean |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| **Records** | *Same-direction records (A1), read on every offer. The head reads them by `SAVED_DIRECT`; NEW reads a record strictly below a STAR leaf by `SAVED_OPPOSITE` (K8, D3).* | | | | | | | | |
| R1 | `r.*/∅` N | `ret.*/∅ → y.h.*/∅` N | `SAVED_DIRECT` record | AT | none (no entry) | `a.h.*/∅` N | `a.h.*/∅` N | applicable (a STAR premise at the path) and inside at the path | `sapp_r1_*` |
| R2 | `r.*/∅` N | `ret.f.*/∅ → y.h.*/∅` N | `SAVED_DIRECT` record | BELOW, `f` admitted | none (no entry) | none | `a.h.[ro-any]` D | head: `SAVED_DIRECT` selects no STAR leaf strictly above a premise (`direct_star_above_none`). NEW: K8 reads it as a view, inside from above; the MAY-form result, `ro` by the ABOVE clause of `moveKind` (`readRecordR_below`) | `sapp_r2_*` |
| R3 | `r.*/{f}` N | `ret.f.*/∅ → y.h.*/∅` N | `SAVED_DIRECT` record | BELOW, `f` excluded | none (no entry) | none | none | the role read needs the exclusion of the leaf to admit `f` (`readRecordR_excluded`); the rev-4 MAY-form model `applyAtCallB` gives `a.h.[ro-any]` D here | `sapp_r3_*` |
| R4 | `r.f.*/∅` N | `ret.*/∅ → y.h.*/∅` N | `SAVED_DIRECT` record | ABOVE | none (no entry) | `a.h.f.*/∅` N | `a.h.f.*/∅` N | applicable: the rest `f` goes below the target path; K8 reads only records below a STAR leaf | `sapp_r4_*` |
| R5 | `r.[ro-any]` D | `ret.f.*/∅ → y.h.*/∅` N | `SAVED_DIRECT` record | BELOW | none (no entry) | `a.h.[ro-any]` D | `a.h.[ro-any]` D | inside from above (an `[any]` leaf, every read); `ro` stays `ro` above a move; K8 changes no `[any]` leaf | `sapp_r5_*` |
| R6 | F: `x.[any-taint]` N | `a.f.*/∅ → ret.h.*/∅` N | `SAVED_DIRECT` record | BELOW | none (no entry) | `y.h.[any-taint]` N | `y.h.[any-taint]` N | inside from above (a must leaf); `above` keeps the must tail and N | `sapp_r6_*` |
| R7 | F: `x.g.[any-taint](T)` N | `a.[any-taint](T) → ret.f.[any-taint](T)` N (a must premise) | `SAVED_DIRECT` record | ABOVE | none (no entry) | `y.f.[any-taint](T)` D | `y.f.[any-taint](T)` D | the provisional lane: the CURRENT read does not select the leaf (a concrete must premise has no applicable part in that read); `SAVED_DIRECT` selects it by the applicable part, so the result is D (`nativeRecordLanes`) | `sapp_r7_*` |
| R7b | F: `x.[any-taint](T)` N | `a.[any-taint](T) → ret.f.[any-taint](T)` N | `SAVED_DIRECT` record | AT | none (no entry) | `y.f.[any-taint](T)` N | `y.f.[any-taint](T)` N | the definite lane: the CURRENT read selects the leaf (inside at the path), so N | `sapp_r7b_*` |
| R8 | F: `x.f.$(T)` N | `a.f.$(T) → ret.$(T)` N | `SAVED_DIRECT` record | AT | none (no entry) | `y.$(T)` N | `y.$(T)` N | a `$` leaf at a `$` premise: inside at the path (and applicable) | `sapp_r8_*` |
| R9 | `r.g.*/∅` N | `ret.f.*/∅ → y.h.*/∅` N | `SAVED_DIRECT` record | APART | none (no entry) | none | none | no path is a prefix of the other | `sapp_r9_*` |
| R10 | F: `x.*(T)/∅` N (model); `x.*(T)/∅` D (engine) | `a.f.[any-taint](T) → ret.[any-taint](T)` N (a must premise, concrete mark) | `SAVED_DIRECT` record | BELOW | none (no entry) | none (model and engine) | `y.[rw-any](T)` D (model); engine Y1R: `r1.[any](T)` D, kind RW, the same | head: `SAVED_DIRECT` selects no STAR leaf above the premise. NEW: the record is read in the role `SAVED_OPPOSITE` (inside from above). The CURRENT read selects nothing, so in the engine the whole leaf is the pending-demotion lane, applied with the role CURRENT. The model applies the leaf in the role `SAVED_OPPOSITE` with no lane. The value is the same: the read from above gives D, and both kind clauses give `rw` for a premise that is not STAR. MEASURED: `SappY1rMustRecordTest` (below) | `sapp_r10_*` |
| **Views** | *Views of the records of the other direction (A2), read on every offer by `SAVED_OPPOSITE`; a STAR leaf reads them also from above (`allowStarInside`). The same in both arms.* | | | | | | | | |
| V1 | `r.*/∅` N | `ret.f.*/∅ → y.h.*/∅` N | `SAVED_OPPOSITE` view | BELOW | none (no entry) | `a.h.[ro-any]` D | `a.h.[ro-any]` D | inside from above (`allowStarInside`); `ro` by the ABOVE clause (`cover_above`); D (TR1) | `sapp_v1_*` |
| V2 | `r.f.*/∅` N | `ret.f.*/∅ → y.h.*/∅` N | `SAVED_OPPOSITE` view | AT | none (no entry) | `a.h.*/∅` N | `a.h.*/∅` N | applicable and inside at the path | `sapp_v2_*` |
| V3 | `r.[wo-any]` D | `ret.f.*/∅ → y.h.*/∅` N | `SAVED_OPPOSITE` view | BELOW | none (no entry) | `a.h.[rw-any]` D | `a.h.[rw-any]` D | inside from above; a `wo` leaf read from above is not `wo` (`sub_read_not_wo`): `moveKind` gives `rw` | `sapp_v3_*` |
| V4 | `r.*/{f}` N | `ret.f.*/∅ → y.h.*/∅` N | `SAVED_OPPOSITE` view | BELOW, `f` excluded | none (no entry) | none | none | the exclusion of the leaf holds the first accessor below it | `sapp_v4_*` |
| **Run rows** | *Rows of the callee in this run (A5), read only when C2 gives the leaf a start; NEW also reads the rows of a PJ start of the leaf on its link by the MAY form (A6, PR).* | | | | | | | | |
| C1 | F: `x.*/∅` N; `w` has the entry `a.[rw-any]` | `a.*/∅ → ret.*/∅` N | run row, own start | AT | `a.*/∅` N / `a.*/∅` N, no link | `y.*/∅` N | `y.*/∅` N | applicable and inside at the path (X3) | `sapp_c1_*` |
| C2 | F: `x.*/∅` N; entry `a.[rw-any]` | `a.fr.*/∅ → ret.fr.*/∅` N | run row, another start (`a.fr.*/∅`), not a PJ link | BELOW | `a.*/∅` N / `a.*/∅` N, no link | none | none | CA13: the CURRENT read gives a STAR leaf nothing below it (`pr_current_none`); no entry lies below the leaf, so no PJ link | `sapp_c2_*` |
| C3 | `r.*/∅` N (M1); `m1` has the entry `ret.f.[ro-any]` | `ret.f.*/∅ → y.h.*/∅` N | PR row: the row of the PJ start `ret.f.$` (key `ret.f.*/∅`) | BELOW | `ret.*/∅` N (EA1) / `ret.f.$` N (PJ), link `ret.f.*/∅` | none (from this row) | `a.h.[ro-any]` D | head: CA13. NEW: PR reads the row by the MAY form `ret.[ro-any]` D; this is the read of `SAVED_OPPOSITE` (`pr_eq_may_form`) | `sapp_c3_*` |
| C4 | `r.*/∅` N (M1) | `ret.*/∅ → y.h.[ro-any]` D | EA1 row (head only; C5 stores it by IA1) | AT | `ret.*/∅` N (EA1) / `ret.f.$` N (PJ) | `a.h.[ro-any]` D | no row | head: inside at the path; `ro` by the AT clause of `callKind`. NEW: no EA1 start, and C5 without IA stores no row of `ret.*/∅` for this entry (`publishPj` gives none); the same fact comes from C3 by PR | `sapp_c4_*` |
| C5 | `r.[ro-any]` D; entry `ret.f.[ro-any]` | `ret.f.*/∅ → y.h.*/∅` N | run row, own start `ret.f.$` (ES1) | BELOW | `ret.f.$` N / `ret.f.$` N, no link | `a.h.[ro-any]` D | `a.h.[ro-any]` D | inside from above (an `[any]` leaf, every read); `ro` by the ABOVE clause of `moveKind`; PJ needs a STAR leaf | `sapp_c5_*` |
| C6 | F: `x.[any-taint]` N; entry `a.[rw-any]` | `a.f.*/∅ → ret.f.*/∅` N | run row, another start (`a.f.*/∅`) | BELOW | `a.[any-taint]` N / `a.[any-taint]` N | `y.f.[any-taint]` N | `y.f.[any-taint]` N | inside from above (a must leaf); `above` keeps the must tail, N. The shape of D7: only this row gives the N fact, so no position rule may skip run rows below a must leaf | `sapp_c6_*` |
| C7 | F: `x.[any-taint]` N; entry `a.[rw-any]` | `a.f.*/∅ → ret.[ro-any]` D (FLOW) | run row, another start (`a.f.*/∅`) | BELOW | `a.[any-taint]` N / `a.[any-taint]` N | `y.[any-taint]` N | `y.[any-taint]` N | the key rule (`keyFires`): F, an N must leaf that holds the premise instance `a.f`, gives `[any-taint]/∅` N. The STAR leaf `x.*/∅` gets none from this row | `sapp_c7_*` |
| C8 | `r.*(T)/∅` D; entry `ret.[rw-any](T)` | `ret.*(T)/∅ → ZERO` (a source in `m`) | run row, own start | AT | `ret.*(T)/∅` D / `ret.*(T)/∅` D | none | none | B: a ZERO result of a non-ZERO premise is a source discharge: a target, no fact. In F the same read gives `zero.$(ZERO)` D | `sapp_c8_*` |
| C9 | `r.g.*/∅` N, field limit 1; entry `ret.[rw-any]` | `ret.*/∅ → y.h.*/∅` N | run row, own companion start `ret.$` (key `ret.*/∅`) | ABOVE | `ret.g.*/∅` N, `ret.$` N / the same | `a.h.[wo-any]` D | `a.h.[wo-any]` D | the call cut: `a.h.g.*/∅` N is over the field limit; the cut keeps `a.h`, kind `wo` (CT1). With the limit 5: `a.h.g.*/∅` N | `sapp_c9_*` |
| C10a | F run 1: `x.f.*/{g}` N | `a.*/∅ → ret.*/∅` N | run row (run 1) | ABOVE | run 1: the leaf subscribes at every call (given) | `y.f.*/∅` D | `y.f.*/∅` D | the applicable read of run 1; the run-1 cover drops the exclusion and gives D. The leaf `x.f.*/∅` N gives `y.f.*/∅` N | `sapp_c10a_*` |
| C10b | F run 1: `x.*/∅` N | `a.f.*/∅ → ret.*/∅` N | run row (run 1) | BELOW | run 1 (given) | none | none | the applicable part takes only leaves at or below the premise; a STAR leaf is inside from above only for `SAVED_OPPOSITE`; run 1 has no PJ and no PR | `sapp_c10b_*` |
| **Targets** | *A target row binds the caller premise (A3 saved, A5t run, A6t PR). The caller layer is N. A `NormalTarget` (a sink) binds only N, and never in B.* | | | | | | | | |
| T1 | F: `a.[any-taint](T)` N | `a.f.$(T) → sink` | saved target (`NormalTarget`) | BELOW | none (no entry) | N | N | inside from above (a must leaf); an N leaf binds N (D4a) | `sapp_t1_*` |
| T2 | F: `a.[rw-any](T)` D | `a.f.$(T) → sink` | saved target (`NormalTarget`) | BELOW | none (no entry) | none (D, dropped) | none (D, dropped) | the leaf is selected (a `DemandTarget` there binds D), but its binding is D, and a sink binds only N | `sapp_t2_*` |
| T3 | F: `a.*(T)/∅` N | `a.f.$(T) → sink` | saved target (`NormalTarget`) | BELOW | none (no entry) | none | none | `SAVED_DIRECT` selects no STAR leaf strictly above the premise; K8 changes records only (D4a) | `sapp_t3_*` |
| T4a | F: `a.*(T)/∅` N (X5); `s` has the entry `a.f.$(T)` | `a.f.$(T) → sink` of the PJ start `a.f.$(T)` | run target (`NormalTarget`) on a PJ link | BELOW | `a.*(T)/∅` D (EA1) / `a.f.$(T)` N (PJ), link `a.f.$(T)` | none | none (D, dropped) | head: the CURRENT read selects no STAR leaf above the premise. NEW: the MAY form selects it, but the binding is D and a sink binds only N (`target_pr_demand_only`): no report from above | `sapp_t4a_*` |
| T4b | F: `a.*(T)/∅` N (X5) | `a.f.$(T) → DemandTarget` of the PJ start `a.f.$(T)` | run target (`DemandTarget`) on a PJ link | BELOW | `a.*(T)/∅` D (EA1) / `a.f.$(T)` N (PJ), link `a.f.$(T)` | none | D | PR on a target row (A6t): the MAY form binds the `DemandTarget` as D | `sapp_t4b_*` |
| T4c | B: `ret.*/∅` N (M1, PR-T1) | `ret.f.*/∅ → DemandTarget` of the PJ start `ret.f.$` | run target (`DemandTarget`) on a PJ link | BELOW | `ret.*/∅` N (EA1) / `ret.f.$` N (PJ), link `ret.f.*/∅` | none | D | as T4b | `sapp_t4c_*` |
| T5 | B: `ret.*(T)/∅` D; entry `ret.[rw-any](T)` | `ret.*(T)/∅ → sink`, of the run and saved | run target and saved target (`NormalTarget`) | AT | `ret.*(T)/∅` D / `ret.*(T)/∅` D | none | none | in B a `NormalTarget` does not bind; a `DemandTarget` there binds D | `sapp_t5_*` |

#### 3.7.1 Where CURRENT and NEW differ

* R2: K8 (D3, the role form). A STAR leaf reads a same-direction record strictly below it as a view: `a.h.[ro-any]` D.
  The head gives none.
* C3: PR (A6, D6). The leaf reads the row of its PJ start on its link by the MAY form: `a.h.[ro-any]` D. The head
  reads the row by the CURRENT read and gives none (CA13).
* C4: no EA1. NEW has no EA1 start, so the EA1 row `ret.*/∅ → y.h.[ro-any]` D does not exist. The head gets
  `a.h.[ro-any]` D from it; NEW gets the same fact from C3 by PR. The caller facts of M1 are equal.
* T4b, T4c: PR on target rows (A6t). A `DemandTarget` of a PJ start binds D on its link; the head binds nothing from
  that row.
* T4a: the result is the same (none), but the reason differs. NEW selects the sink premise by PR and drops the D
  binding (a sink binds only N, HC13).
* The start column of C3, C4, T4a-T4c: the head starts the EA1 start `x.q.*/∅` at the leaf path; NEW starts the PJ
  start at the entry path (no EA1) and records the PR link.
* R10: K8 (D3). A STAR leaf reads a must-premise record strictly below it: `y.[rw-any](T)` D; the head gives none. The
  engine arm Y1R gives the same value (measured below).

#### 3.7.2 R10 in the engine (MEASURED, 9 Dec)

Test `SappY1rMustRecordTest` on `proto/sapp-gate-20261209` (worktree `sapp-20261208/wt-gate`, commit `a4c3c5afd`).
One forward restricted run (run 3), F `r1 = m(p)` in `k`:

* `k` has the entry `x.[any](T)` (kind rw). `root` passes `c.[any](T)` D, so C2 gives `k` the start `x.*(T)/∅` D.
  This start is the caller leaf. It is D, not N: in the engine a TAINT STAR fact comes only from a C2 start, which is
  D. A source edge cannot have a STAR TAINT target (`CompiledEdge`: "A concrete exact premise cannot have a STAR
  target"), and a STAR edge keeps the tail of the fact it moves. The model gives the same value for the N and the D
  leaf (`#eval`; only the N leaf is pinned in Lean).
* `m` has no entry, so it has no start. Its saved FORWARD record is `x.f.[any-taint](T) → ret.[any-taint](T)` N.

| Arm | Reads of the leaf | Lanes | Fact at `r1` | `y1rCall` |
| --- | --- | --- | --- | --- |
| head (no arm) | `SAVED_DIRECT`: none | — | none | 0 |
| `Y1R` | `SAVED_OPPOSITE`: `x.*(T)`; CURRENT: none | one lane, pending demotion (the whole leaf) | `r1.[any](T)` D, kind RW | 1 |

Where the paths differ (the value does not):

* The role. Engine: `SAVED_OPPOSITE` selects the leaf (`PersistedSummaryReplay.kt:38`), and
  `RunMethodCallServices.applyRecord` (`:623`) applies the pending lane with the role CURRENT. Model: `readRecordR`
  applies the whole leaf with the role `SAVED_OPPOSITE`.
* The lane. Engine: `nativeRecordLanes` (`LocalRelationApplication.kt:21-29`) splits by the CURRENT read; here it
  selects nothing, so the whole leaf is the pending-demotion lane, and the results are demoted to D. Model: `applyRaw`
  demotes only in the role `SAVED_DIRECT`, so there is no lane here.
* The layer. The leaf lies strictly above the premise. Engine `EdgeApplication.taint`: `put(Layer.DEMAND, aboveTail,
  ...)`, with `aboveTail = ANY` for an `[any-taint]` target. Model `above`: `[any]` with the demand flag. So the
  result is D with or without the demotion.
* The kind. The engine's `kindOf` gives RW for an `[any-taint]` target (`else -> AnyKind.RW`). Its `callKind` and
  `moveKind` also return RW for a premise that is not STAR (`ce.fromTail != Tail.STAR`). Lean `callKind` gives `rw`
  for a `.must` conclusion, and both clauses give `rw` for a premise that is not STAR. So the role cannot change the
  kind of a must-premise row.

So for one STAR leaf and a must-premise record, the engine arm and the model agree. The test checks one leaf; a packet
that the CURRENT read selects in part (two lanes) is not checked.

#### 3.7.3 Not in the model

* The loop sites: the replay at a loop boundary, the exit port in a memo key, and D9 (no memo). The model has one call
  and no loop.
* The layer of a target link: "D if the link is D" (§3.5 `bind`). `targetBind` reads the caller layer and the leaf
  layer only, so a D start does not make a binding D in the model.
* The store laws (LJ5, HS2) and C5 are inputs: the rows are given after the store. Only C4 checks C5 (`publishNew`,
  `publishPj`) for the one row it needs.
* The target of a source discharge (C8): the model drops the fact but does not produce the target.

## 4. C5 and the hand-off without IA

Blurb: each PJ start is a C2 image inside its entry, so C5 binds it with the CURRENT test, `lookupPrefixes` finds its
pairs, and the hand-off gives an exit inside the old entry. IA1-IA4 go. The restriction is an intersection again (F70).
Same in F and B.

### 4.1 The rules

```
canStoreInitialNEW(entry, start) := validDemand(entry) ∧ primaryImage(start)     -- the NF1 part of §4; IA1 DROPPED
pairsOf(start)                   := byEntry.lookupPrefixes(start path)            -- CURRENT; IA3 DROPPED
restrict(start → conclusion, pair)                                              -- CURRENT (IA2 was CURRENT code)
handoff(a selected D row j → leaf) := (guidancePattern(leaf), j)                 -- CURRENT; j = the PJ start, inside the
                                                                                 -- old entry: IA4 DROPPED
the NZ5c budget of the next run  := min(L, depth(p) + 1)                          -- r43: min(L, depth(q) + 1)
```

| # | Rule | r43 | NEW | Code (head) | Lean |
| --- | --- | --- | --- | --- | --- |
| IA1 | the C5 image | `aboveImage` admits the EA1 start | DROPPED: the PJ start is in the CURRENT image | `canStoreInitial` (`aboveImage` out) | `pj_in_image`, `pj_image_cur`, `canStoreInitialPj_cur`; VECTOR `ea1_not_in_image_pj` |
| IA2 | the row premise | the premise `x.q.*/∅` stays | the premise is the PJ start; the restriction is CURRENT | none | — |
| IA3 | the pair lookup | `byEntry.around` | DROPPED: `lookupPrefixes` (`DemandStore.kt:79`, `:247`) | `around` → `lookupPrefixes` | `pj_lookup` |
| IA4 | the exit | `x.q.*/∅`, wider than the entry | DROPPED: the PJ start, inside the entry | CURRENT code | `pj_exit_inside`, `budget_mono`, `pj_budget_gt` |

### 4.2 Examples (they replace IAE1-IAE3)

| # | Pair of `m` (consumer run) | PJ start | Row | Stored row | Next pair | Label |
| --- | --- | --- | --- | --- | --- | --- |
| PJE1 (IAE1) | (`ret.f.[ro-any]`, `y.*/∅`), B run 2 (M1, EAE1) | `ret.f.$` N | `ret.f.$ → y.h.$` N, re-keyed (NZ1) `ret.f.*/∅ → y.h.*/∅` N | the same (CURRENT the same) | none: an N row gives a record (N2) | MEASURED (carrier); PROVED `m1_c5` |
| PJE2 (IAE2) | (`ret.f.[ro-any]`, `y.g.*/∅`) | `ret.f.$` N | `ret.f.*/∅ → y.h.*/∅` N | none: `y.h` is apart from the exit `y.g` | — | INFERENCE (the CURRENT §5 cells) |
| PJE3 (IAE3) | (`ret.f.[ro-any]`, `y.*/∅`) and (`ret.g.[rw-any]`, `z.*/∅`) | `ret.f.$` N and `ret.g.*/∅` N | a row of each start | each row under the pair of its own entry | the exits `ret.f.*/∅` and `ret.g.*/∅` | INFERENCE; the starts PROVED (`m3_c2`) |
| PJE4 | (`ret.n.[rw-any]`, `y.*/∅`), B run 2 (M2) | `ret.n.*/∅` N | `ret.n.*/∅ → y.h.[ro-any]` D | the same | F: (`y.h.[any]`, `ret.n.*/∅`), pair kind `ro`; r43: (`y.h.[any]`, `ret.*/∅`). With `L = 2` the NZ5c budget is 2 (r43: 1), so `y.h.*/∅ → ret.n.h.*/∅` N stays N (r43: `ret.n.[wo-any]` D, CT1) | MEASURED (carrier); PROVED `m2_c5_handoff` |
| PJE5 | F: (`z.g.[rw-any]`, `ret.*/∅`) (EAC1) | `z.g.*/∅` N | `z.g.*/∅ → ret.*/∅` N | the same; no row `z.*/∅ → ret.*/∅` N is made (r43: stored by IA1) | none (N) | PROVED `c5_pj` |

### 4.3 PO-E2-4 with PJ (any-kinds.md §4.2.2)

Blurb: r43 closes the PO-E2-4 induction at a TAINT-only pair with EA1: the TAINT STAR added fact above a FLOW entry
`e'` gets the FLOW start `e.*/∅`, whose locations contain those of the TAINT start (`ea1_covers_taint_star`). With PJ,
the FLOW start is the at-entry cell at `e'`.

| # | Step | Content | Label |
| --- | --- | --- | --- |
| PO4-P1 | the FLOW cover inside `e'` | a TAINT added fact meets a FLOW entry at any position, and the FLOW starts of that entry cover or serve every common location | PROVED `taint_added_flow_cover_pj` |
| PO4-P2 | not above `e'` | the PJ start does not hold the root `x.q` of the TAINT start `x.q.*(markT)/∅`, so `covered(T)` of §4.2.2 holds inside `region(e')` only | VECTOR `pj_covers_taint_star` |
| PO4-P3 | the part that needs the cover | ES2 needs the FLOW side only below a TAINT `[ro-any]` entry (E2-S2). A TAINT `ro` leaf comes from statement edges, which give the FLOW leaf too (B24), so it lies under the FLOW entry `e'`. The PJ start at `e'` gives a FLOW record (N2) or a FLOW pair inside `e'` (N1) for it | INFERENCE (B24); MEASURED (carrier) on E2V1 wrapped (§6.2) |
| PO4-P4 | outside `e'` | a TAINT `rw` leaf (a TAINT-only edge, CO2) gives an `rw` pair, and C2 gives an ordinary STAR start at an `rw` entry: no FLOW cover is needed | VERIFIED (any-kinds.md PO4-2, PO4-7) |

# Part C. Examples

## 5. The motivation examples M1-M6 (B)

Blurb: the programs and the run tables of the design note §4 (`AltEa1Sample.java`, `AltEa1ExamplesTest`; the field
limits `1, 1, 2, 3, 4, 5`; each launch ends with `NO_DEMAND_EDGE`). In each `k` method the B added fact at the callee is
the STAR fact `r.*` of `w.f = r;`. "No EA1" is CURRENT C2 with the other round-43 rules. The NEW column: the callee rows
are MEASURED on the carrier arm (its second start is the PJ start); the caller rows are the PR results of the Lean
model (INFERENCE for the engine until the proto of §10).

| # | Shape | No EA1 | r43 (EA1) | NEW (PJ + PR) |
| --- | --- | --- | --- | --- |
| M1 | the callee moves `y.h` into `ret.f` (EAE1) | 0 (run 3) | 1 (run 5) | 1 (run 5) |
| M2 | the callee writes below `ret.n` (an `rw` entry) | 0 (3) | 1 (5); `m2` runs in runs 3, 4, 5 | 1 (5); after run 2 `m2` runs in run 3 only |
| M3 | two entries `ret.f`, `ret.g` | 0 (3) | 1 (5) | 1 (5) |
| M4 | `k4` overwrites `r.g`: the added fact `r.*/{g}` | 0 (3) | 1 (5); work for `a.k` | 1 (5); no `a.k` demand (INFERENCE) |
| M5 | `k5` overwrites `r.f` | 0 (3) | 0 (3) | 0 (3) |
| M6 | a callee source outside its entry | 1 (3) | 1 (3) | 1 (3) |

### 5.1 M1: a move into a field of the result (EAE1)

```java
static Obj m1(Obj y) { Obj ret = new Obj(); Object t = y.h; ret.f = t; return ret; }
static Obj k1(Obj a) { Obj r = m1(a); Obj w = new Obj(); w.f = r; return w; }
public static void entryM1() {
    Obj a = new Obj(); Inner h = new Inner(); h.q = src(); a.h = h;
    Obj x = k1(a);
    sink(x);                       // true route a.h.q -> x.f.f.q
}
```

| Run | r43 (EA1) | NEW (PJ + PR) | Lean |
| --- | --- | --- | --- |
| 1 F | `m1: y.*/∅ → ret.f.[ro-any]` D; `k1: a.*/∅ → ret.f.[rw-any]` D | the same | — |
| 2 B | `m1` start `ret.*/∅` N (EA1): `ret.*/∅ → y.h.[ro-any]` D. `k1: ret.f.*/∅ → a.h.[ro-any]` D | `m1` start `ret.f.$` N (PJ): `ret.f.*/∅ → y.h.*/∅` N (a record). `k1` reads it by PR: `ret.f.*/∅ → a.h.[ro-any]` D | `m1_c2`, `m1_c5`, `m1_pr` |
| 3 F, pairs | `m1: (y.h.[any], ret.*/∅)` (IA4); `k1: (a.h.[any], ret.f.*/∅)` | `k1: (a.h.[any], ret.f.*/∅)`; `m1`: none | — |
| 3 F, rows | `m1: y.h.*/∅ → ret.f.*/∅` N; `k1: a.h.*/∅ → ret.f.f.*/∅` N | `m1` does not run; `k1: a.h.*/∅ → ret.f.f.*/∅` N through the B record of `m1` | — |
| 5 F | an N hit: confirmed | an N hit: confirmed | — |

### 5.2 M2: a write below the result (an `rw` entry)

```java
static Obj m2(Obj y) { Obj ret = new Obj(); Obj mid = new Obj(); mid.h = y.h; ret.n = mid; return ret; }
static Obj k2(Obj a) { Obj r = m2(a); Obj w = new Obj(); w.f = r; return w; }
// entryM2 as entryM1, with k2; true route a.h.q -> x.f.n.h.q
```

F run 1 cuts `ret.n.h` at `L = 1`, so the entry of `m2` is `ret.n.[rw-any]`.

| Run | r43 (EA1) | NEW (PJ + PR) | Lean |
| --- | --- | --- | --- |
| 2 B | `m2` start `ret.*/∅` N: `ret.*/∅ → y.h.[ro-any]` D | `m2` start `ret.n.*/∅` N: `ret.n.*/∅ → y.h.[ro-any]` D. `k2` by PR: `ret.f.*/∅ → a.h.[ro-any]` D | `m2_c2`, `m2_pr` |
| 3 F, pairs | `m2: (y.h.[any], ret.*/∅)`: budget 1 | `m2: (y.h.[any], ret.n.*/∅)`: budget 2 | `m2_c5_handoff` |
| 3 F, rows | `m2: y.h.*/∅ → ret.n.[wo-any]` D (cut at `ret.n`) | `m2: y.h.*/∅ → ret.n.h.*/∅` N (a record) | `m2_c5_handoff` |
| 4 B | `m2` runs again: `ret.n.*/∅ → y.h.[ro-any]` D | `m2` does not run | — |
| 5 F | `m2: y.h.*/∅ → ret.n.h.*/∅` N; `k2: a.h.*/∅ → ret.f.n.h.*/∅` N: confirmed | `k2: a.h.*/∅ → ret.f.n.h.*/∅` N: confirmed | — |

### 5.3 M3, M4 and M5: two entries and the exclusion of the added fact

```java
static Obj m3(Obj y) { Obj ret = new Obj(); ret.f = y.h; ret.g = y.k; return ret; }      // m4 is the same method
static Obj k4(Obj a) { Obj r = m4(a); r.g = new Object(); Obj w = new Obj(); w.f = r; return w; }
static Obj k5(Obj a) { Obj r = m4(a); r.f = new Object(); Obj w = new Obj(); w.f = r; return w; }
// k3 as k1. entryM3, entryM4: src() at a.h.q and at a.k.q. entryM5: src() at a.h.q only.
```

| # | Run 2 B, r43 (EA1) | Run 2 B, NEW (PJ + PR) | Lean |
| --- | --- | --- | --- |
| M3 | one start `ret.*/∅`: `ret.*/∅ → y.h.[ro-any]` D, `ret.*/∅ → y.k.[ro-any]` D; run 3: two `m3` pairs with the exit `ret.*/∅` | two PJ starts `ret.f.$`, `ret.g.$`: `ret.f.*/∅ → y.h.*/∅` N, `ret.g.*/∅ → y.k.*/∅` N (two records); PR: `a.h.[ro-any]` D, `a.k.[ro-any]` D; run 3: `m3` does not run | `m3_c2`, `m3_pr` |
| M4 | the start `ret.*/∅` (`{g}` goes): both rows; `k4: ret.f.*/∅ → a.h.[rw-any]` D and `→ a.k.[rw-any]` D; run 3: `m4` runs from `y.h` and `y.k` (work for the overwritten route) | one PJ start `ret.f.$` (`{g}` excludes `ret.g`): `ret.f.*/∅ → y.h.*/∅` N; PR: `a.h.[ro-any]` D only; run 3: `m4` does not run, `k4` gets no `a.k` pair | `m4_c2`, `m4_pr` |
| M5 | the added fact `r.*/{f}` holds no location of `ret.f`: none | none | `m5_c2`, `pr_kinds` |

### 5.4 M6: a callee source outside its entry

```java
static Obj m6(Obj y) { Obj ret = new Obj(); ret.f = y.h; ret.g = src(); return ret; }
// k6 as k1; entryM6 puts srcU() (mark U) at a.h.q, so that m6 has the F run-1 entry ret.f. True route: src() -> x.f.g.
```

The route lies outside the entry. The run-1 record `m6: ZERO → ret.g.$(T)` N carries it in every arm: `k6` gets
`ZERO → ret.f.g.$(T)` N in run 3 (confirmed). The EA1 start `ret.*/∅` adds only the D row for the `U` region; the PJ
start `ret.f.$` gives `ret.f.*/∅ → y.h.*/∅` N. MEASURED (every arm).

### 5.5 Recursion

The writer fixture (`WordChunkWriteReadTerminationTest`, "two sided recursive writer diagnostic"): `next =
writer(target)` has the added fact `ret.*` above the entry `ret.4`. r43: IA4 hands off the exit `ret.*/∅`; NZ5c then cuts
at depth 1 and gives the old entry again, so the demand store repeats every 4-6 runs (MEASURED, 7 Dec). NEW: the exit is
the PJ start, inside the entry, so the cycle goes; the demand grows by one field per B/F pair of runs, as with the
candidates A and C of `ea1-cycle/design.md` (INFERENCE). The 4 recursive tests reach no natural end before the run
limit (D-E4).

## 6. E2V1 (any-kinds.md EAE1-EAE3)

### 6.1 The three shapes

| # | Shape | Without EA1 | r43 (EA1 + IA) | NEW (PJ + PR) | Label |
| --- | --- | --- | --- | --- | --- |
| EAE1 | plain: `m3` as EAV1, `k3` as `k1` | the route is lost (no start, no link, `NO_DEMAND_EDGE` at run 3) | confirmed (run 5) | confirmed (run 5), as M1 | MEASURED (carrier); PROVED (`m1_c2`, `m1_pr`) |
| EAE2 | wrapped: `m` with the `cond` rule | lost (ES2f at `k` in F run 3) | confirmed | confirmed (§6.2) | MEASURED (carrier); PROVED (`e2v1_wrapped_c2`) |
| EAE3 | direct: the added fact at `m` is `[any]` | confirmed | confirmed: EA1 does not apply | confirmed: PJ does not apply | MEASURED |

### 6.2 E2V1 wrapped

`m` has the TAINT pair (`ret.[rw-any](markT)`, `y.*(markT)/∅`) (from the `cond` rule) and the FLOW pair
(`ret.f.[ro-any]`, `y.*/∅`). In B run 2 `k` has the FLOW fact `r.*/∅` N and the TAINT fact `r.*(markT)/∅` D at the
call.

| Added fact | r43 (EA1) | NEW (PJ) | Lean |
| --- | --- | --- | --- |
| `r.*/∅` N (FLOW) | `ret.*/∅` N (EA1 at the FLOW entry `ret.f`) | `ret.f.$` N | `e2v1_wrapped_c2` |
| `r.*(markT)/∅` D (TAINT) | `ret.*(markT)/∅` D (CURRENT, the TAINT entry) and `ret.*/∅` N (EA1 at the FLOW entry: EAD3) | `ret.*(markT)/∅` D and `ret.f.$` N (PJ at the FLOW entry; PO4-P1) | `e2v1_wrapped_c2` |

The row of `ret.f.$` is `ret.f.*/∅ → y.h.*/∅` N, a FLOW record. In run 3 `m` has no FLOW pair and does not run; `k`
passes the call through the FLOW record; confirmed in run 5 (MEASURED, carrier). In r43 the FLOW pair is (`y.h.[ro-any]`,
`ret.*/∅`) (IA4), and `m` runs again.

## 7. The added-fact table and the vectors

### 7.1 By added fact (they replace EAC1-EAC10)

F; the callee `n(z)` has the FLOW pair (`z.g.[rw-any]`, `ret.*/∅`) rw, unless the row says otherwise; the call is `n(r)`,
and the added fact is the caller fact of `r` bound to `z`. C2K needs a start for every location that the added fact
and the region `z.g` share. Lean: `eac_pj` (NEW), `eac_above_cases`, `eac_current_and_rows` (CURRENT, r43).

| # | Demand of the callee | Added fact | CURRENT | r43 (EA1) | NEW (PJ) |
| --- | --- | --- | --- | --- | --- |
| EAC1 | (`z.g.[rw-any]`, `ret.*/∅`) | `z.*/∅` N | none: C2K fails | `z.*/∅` N | **`z.g.*/∅` N** |
| EAC2 | the same | `z.*/{h}` N | none | `z.*/∅` N (`{h}` goes) | **`z.g.*/∅` N** |
| EAC3 | the same | `z.*/{g}` N | none | none | none |
| EAC4 | the same | `z.$` N | none | none | none |
| EAC5 | the same | `z.$(markT)` D | none | none | none (`nze6c_pj`) |
| EAC6 | the same | `z.[rw-any]` D | `z.g.*/∅` N | `z.g.*/∅` N | `z.g.*/∅` N (CURRENT) |
| EAC7 | the same | `z.*(markT)/∅` D | none | `z.*/∅` N | **`z.g.*/∅` N** (the FLOW entry binds the mark `*`) |
| EAC8 | (`z.g.[rw-any](markT)`, `ret.*(markT)/∅`) rw | `z.*(markT)/∅` D | none | `z.*(markT)/∅` D | **`z.g.*(markT)/∅` D** |
| EAC9 | (`z.g.[rw-any]`, `ret.*/∅`) and (`z.h.[rw-any]`, `y.*/∅`) | `z.*/∅` N | none | one start `z.*/∅` N | **`z.g.*/∅` N and `z.h.*/∅` N** (PJg) |
| EAC10 | B: `m3`'s pair (`ret.f.[ro-any]`, `y.*/∅`) ro | `ret.*/∅` N at `r = m3(a)` | none: the route is lost (EAE1) | `ret.*/∅` N | **`ret.f.$` N** (ES1 at the entry) |
| NZE6c | (`z.g.[rw-any]`, `ret.*/∅`) | `z.*/∅` D (a FLOW D STAR fact, NZE6a) | none | `z.*/∅` N | **`z.g.*/∅` N** (`nze6c_pj`) |

### 7.2 Vectors against EA1

| # | Vector | Content | Lean |
| --- | --- | --- | --- |
| V1 | EA1 analyzes outside the entry | the EA1 start `x.*/∅` above the entry `x.0` holds `x.1`; the PJ start is inside `x.0` | `ea1_outside_entry` |
| V2 | EA1 drops the exclusion | the added fact `x.*/{1}` above the entry `x.0`: the EA1 start holds `x.1`, which the added fact excludes (M4) | `ea1_drops_exclusion` |
| V3 | the EA1 start is not a CURRENT image | C5 without IA1 admits no EA1 start | `ea1_not_in_image_pj` |
| V4 | the wide exit | with `depth(q) + 1 < L` the EA1 exit cuts a D conclusion shallower than the PJ exit (M2) | `pj_budget_gt`, `m2_c5_handoff` |

### 7.3 EAV1 stays

EAV1 (any-kinds.md §4.4) shows why no `$` start goes at `x.q`: `ret.$` at `r = m3(a)` gives no row, since the root of
`ret` is not moved. PJ gives the `$` start at the entry path `ret.f` (ES1), where the moved region of `ret.f` is served
(ES-S3). In B, `m3`'s pair (`ret.f.[ro-any]`, `y.*/∅`) ro with the added fact `ret.*/∅` N gives `ret.f.$` N (`eac_pj`,
EAC10). VECTOR `ea1_dollar_vector` (any-kinds.md) stays.

# Part D. Landing

## 8. Code (for the implementation proposal; no engine change in this spec)

| # | Item | Head | NEW |
| --- | --- | --- | --- |
| K1 | `RestrictedInitialPolicy.emit`, the EA1 cell after `:62` | the start `x.q.*(boundMark)/∅` | `emitAdmissions(e, project(e, a), layer(a), entryInfo(e))` for each entry below the added fact; the legality as for every start |
| K2 | `FrozenDemandTrie.kt:129-133`, the DFS below a STAR added fact | kept | kept (U8) |
| K3 | `canStoreInitial` | `aboveImage` (IA1) | out |
| K4 | `DemandStore.kt:79`, `:247` | `byEntry.around` (IA3) | `lookupPrefixes` |
| K5 | the delivery of the rows of a PJ start (`SubscriptionManager.matches`, `RunMethodCallServices` row application) | the CURRENT read of the added fact | on a PJ link, the CURRENT read of `mayForm(c)`, for the publications whose premise is the PJ start (after NZ1). For a row this equals the `SAVED_OPPOSITE` read (`allowStarInside`, `Summary.kt:128`; the ABOVE clause, `EdgeApplication.kt:323`, `:360`), so either form can carry it (U3) |
| K6 | `applyTarget` (`RunMethodCallServices.kt:507-522`) | the CURRENT read of the added fact | on a PJ link, the CURRENT read of `mayForm(c)` for the target rows of the PJ start: the binding is D (HC13). Not the `SAVED_OPPOSITE` role: it binds in the layer of the leaf |
| K7 | the hand-off, NZ5c | CURRENT code; the EA1 exit | CURRENT code; the PJ exit |
| K8 | only with D-E2 (b): every read of a same-direction record: at a call (`replayPersistedSummaries`, `PersistedSummaryReplay.kt:23-30`), in the loop replay (`MethodBlockRuntime.replaySaved`) and in the loop observation (`LocalRelationApplication.applyRecord`) | `SAVED_DIRECT`: a STAR leaf reads no record premise below it | rev 5: the role `SAVED_OPPOSITE` (as a view, E5). The role changes only the reads of a STAR leaf from above (`allowStarInside`, `Summary.kt:128`; the ABOVE clauses, `EdgeApplication.kt:323`, `:360`), so every other read stays as it is. For an admitted record the result equals the CURRENT read of `mayForm(c)` (`readRecordR_below`); the role also checks the exclusion of the leaf (`readRecordR_excluded`) and keeps its protection mask (`retainProtection`, `ApOps.kt:73`), which a new MAY-form fact does not. The provisional lane of a must premise (`nativeRecordLanes`) keeps the role CURRENT, as at the head; a STAR leaf above a must premise is all provisional, so its result is D (§3.7 R10, MEASURED). The SA cover replays (SA3, SA4, `RunMethodCallServices.kt:732`) keep `SAVED_DIRECT` (memory rule: no cover beyond SA) |

The PJ link needs no new field: at the call the engine knows the caller leaf, the start and the callee entries
(`readsPr`). The implementation can keep the link in the subscription that C2 makes for the start; that is a cache of a
function of the inputs, not a guard bit (memory rule "no new flags"). The subscription of the added fact reads every
candidate premise at or below the leaf (§3.4, E1), so the PJ link must limit the MAY-form read to the PJ premises;
without the limit the read is option (1) of D-E2 on E1 and E2.

## 9. Tests

This spec does not change `spec/any-kinds.md` (D-P2): it is a new work on top of round 43.

Tests that pin the behavior of the head (to change in the proto, each with its reason):

| Test | What it pins | Expected change |
| --- | --- | --- |
| `AnyKindEmissionTest` (EA1a-c, EE1) | the EA1 start | the PJ start (§2.2) |
| `EmissionTest` (canonical emission) | the EA1 cell | the PJ cell |
| `RedesignedInitialEmissionTest` | the EA1 start | the PJ start |
| `RestrictedDemandBoundaryTest` (2 cases) | IA1, IA3 | the CURRENT image and lookup |
| `AbstractDemandExclusionTest` (the group that the carrier and no-EA1 arms changed) | the EA1 start and its exit | the PJ start and its exit |
| the 4 recursive tests (D-1 pins) | the IA4 cycle | growth only (D-E4) |
| NEW: `AltEa1ExamplesTest` (M1-M6), `Ea1RecallE2V1Test` | — | the NEW columns of §5, §6; the PR rows `[ro-any]`; no `a.k` row in M4 |
| NEW: a unit check | — | the PJ start equals the carrier start on every EA1 cell |
| NEW: M7, a target inside the entry region | — | `m7(y) { ret = new Obj(); ret.f = cond() ? y.h : src(); return ret; }` (the source inside the entry `ret.f`), and a sink variant in F: the target row of the PJ start binds as D (HC13); the result as the head |
| NEW: `De2ExamplesTest` (X1-X5, §3.4.1) | — | the results of the option that the user selects for D-E2; X2 and X3 in both orders of the publications; X4 and X4b pin C4a and C4b |
| NEW (rev 5): `SummaryApplicationSoundnessTest` (root project, 25 tests; T1 is `SummaryApplicationSample.java`) | the head fails the 2 T1 broad tests (0 confirmed; the 17 Nov loss) | with K8: 1 confirmed in each; the named controls as before |
| `OrdinaryAlignmentSoundnessTest` (2 tests, 165) | the old missed witness | with K8 the witness is found (pin again) |
| `NestedSavedReplayCycleComponentsTest` (1 test) | "a same-direction record is not read from above" | with K8 it is read; the result is D, equal to the view result in the same test (pin again) |
| NEW (rev 5): the break tests of §3.6 (`SappX1cBreakTest` a5, a6, c2, c3, `r1`, `r1b`, `r3`; `SappGateBreakTest`) | — | pin D7, D8 (the run rows below a leaf stay read) and D9 (a repeat skip needs the destination) |

## 10. Proto and gate plan

1. Proto `proto/ea1-pj-20261209` from the head: K1, K3-K6 of §8.
2. The unit check of §9, and the PR law on the engine: the PR result equals the CURRENT result of the MAY form on
   the M1-M4 rows; the PJ link reads no other premise (§3.4 C1-C3 give nothing); a PJ row that leaves the index
   under the aligned cover is served by the covering row (B12).
3. Recall: `AltEa1ExamplesTest` (with M7) and `Ea1RecallE2V1Test` give the NEW columns; the traces show N3 as §3.3
   says, and the D target bindings of M7.
4. The dataflow and jvm suites, with every included build (memory: the Gradle gate misses included builds); list each
   changed test and its reason.
5. Projects, paired with the head, one launch at a time: Stirling-PDF (expected: forward run 7 near the step-1 arm
   without EA1 + IA; `InviteLinkController:285` stays; `AdminLicenseController:337` goes or is traced, D-E5), Conductor
   (barriers 3-5 and runs 3-5 near the arm without EA1 + IA), OWASP (the end and 2,633 results).
6. The 4 recursive tests: compare with the candidates A and C (D-E4).
7. Counters on the proto branch only (D-E7): P-1 the PJ starts, their N and D rows, the time in their methods; P-2 the
   PJ starts that repeat a start of an earlier run (C-b); P-3 the PJ starts whose PR rows C5 of the caller drops (C-a);
   P-4 the PJ starts of an added fact that also has a start at or above them in the same callee (C-c); P-5 the PR
   results that are D where the r43 read of the EA1 row gives N (HC2); P-6 the offers where a STAR leaf has a
   same-direction record strictly below it, the callee has no entry below it, and the leaf reads no row or record at
   or above it in that callee (§3.4 C4), split by the start of the record: P-6a a PJ start (C4a, HC14), P-6b another
   start (C4b). Compare P-1..P-4 with the EA1 starts of the head; P-6b also on the head.

## 11. Decisions

Answered (user, 8 Dec):

| # | Question | Answer |
| --- | --- | --- |
| D-E1 | Replace EA1 + IA1-IA4? | (a) PJ + PR |
| D-E3 | PJh: a PJ start below an entry that already has a start for the same added fact | (a) no skip, SA decides |
| D-E4 | The 4 recursive tests | (a) pin them again to the PJ behavior after the proto |
| D-E5 | The gate for the two extra Stirling-PDF results | (a) `InviteLinkController:285` stays, `AdminLicenseController:337` goes or is traced |
| D-E6 | A lazy rule (idea II, or PA with the keep K1-K3) | (a) no |
| D-P2 | Does this work update `spec/any-kinds.md`? | no: it is a new work on top of round 43 |
| D-P1 | PJ-S: the TAINT static added fact `static.C.*(markT)` above the TAINT entry `static.C.f.[rw-any](markT)` gets the TAINT PJ start `static.C.f.*(markT)/∅` D, where r43 has none (HC10) | (a) keep it: it is the C2K cell at the entry path, and the legality is the CURRENT legality of that start |

Open:

| # | Question | Options (recommendation first) |
| --- | --- | --- |
| D-E2 | How wide is PR? (§3.4.2, the examples X1-X5) | (b) the PJ links, and every same-direction record below a STAR leaf read as a view (K8 in the role form, rev 5): keeps the r43 read of X4 (C4a), closes C4b (T1: a route needs it at the head), passes the gate as the arm Y1R (§3.6.1), more D demand for records; (a) only the PJ links (the rule of §3.1): HC14 stays, the proto must show that no route needs C4a; (c) (1), the opposite read on every deeper edge: also new demand in C3 (X3) and new reports (X5) |
| D-E7 | The proto counters P-1..P-6 | (a) yes, on the proto branch only; (b) no |

# Part E. Lean and limits

## 12. Lean model

`lake build` passes; every theorem of both files uses only `propext` and `Quot.sound` (`#print axioms` at the end of
each file). The proofs are constructive (no `Classical.choice`).

`ApSpec.PjPr` (on the set model of `ApSpec.AnyKindsEmission`: one base, paths of field numbers, the marks `flow` and
`taint`, no layers):

| Group | Theorems |
| --- | --- |
| the rule and the cell | `admissionsNew_of_not_ea1`, `project_not_ea1`, `pj_at_entry_cell`, `pj_off`, `pj_cell`, `ea1_start` |
| C2K and the locations | `c2_contract_pj`, `pj_locs_inside`, `pj_locs_in_ea1`; VECTORS `ea1_outside_entry`, `ea1_drops_exclusion` |
| DK3, EM1 | `pj_current_none`, `pj_covered_by_current`, `em1_pj`, `em1_join_pj` |
| the C5 image and the lookup | `base_start_mark`, `base_in_image`, `pj_in_image`, `pj_image_cur`, `pj_lookup`; VECTOR `ea1_not_in_image_pj` |
| the read | `emit_pj_readable`, `pr_elsewhere_current`, `ca13_unchanged`; VECTOR `pr_needed` |
| the PR kind | `pr_may_form_ro`, `pr_call_ro`, `pr_move_ro`, `pr_kind_eq_may_form`, `pr_excluded_none`; VECTOR `pr_move_excl_vector` |
| the hand-off | `pj_exit_inside`, `budget_mono`, `pj_budget_gt` |
| PO-E2-4 | `taint_added_flow_cover_pj`; `pj_covers_taint_star` (with a VECTOR part) |

`ApSpec.PjPrOps` (on the executable operations of `ApSpec.AnyKindsOps`):

| Group | Theorems |
| --- | --- |
| PJ in `emit` | `emitNew_of_ea1_none`, `ea1_none_of_not_pj`, `emitPj_off`, `emitPj_on` |
| C5 | `canStoreInitialPj_cur`, `canStoreInitialPj_new` |
| the PR law | `pr_eq_may_form` from `selects_pr`, `concatProd_pr`, `callKind_pr`, `keyFires_pr` (helpers `prefix_not_longer`, `prefix_append_true`, `relPos_above`, `len_lt_ne`, `drop_rest`, `applicable_above`, `definite_not_must`, `inside_above_star`, `inside_above_any`); `pr_current_none` |
| the target rows (HC13) | `target_pr_demand_only`, `target_pr_selects` (the model `targetBind` of `applyTarget`, and `targetPr`) |
| the store laws (§3.4.3) | the models `specializeFlow`, `alignedCovered` (LJ5) and `hzCoversFlow` (HS2), used by the example checks |
| the application at a call (§3.5) | the model `CallInput`, `readRunRow`, `applyAtCall`, `applyAtCallB`; `readRunRow_off`, `applyAtCall_no_links` |
| K8 in the role form (§3.5, §3.6 D3; rev 5) | the model `strictlyBelow`, `readRecordR`, `applyAtCallR`; `direct_star_above_none`, `readRecordR_below`, `readRecordR_excluded`, `readRecordR_off`, `applyAtCallR_mem`, `applyAtCallR_not_star` |
| the example checks (`Ex`) | `pja_flow`, `pjb_taint`, `pjc_taint_added_flow_entry`, `pjdef_none`, `pj_other_cells_unchanged`, `m1_c2`, `m2_c2`, `m3_c2`, `m4_c2`, `m5_c2`, `pj_h`, `eac_pj`, `pj_static`, `pj_static_flow`, `nze6c_pj`, `e2v1_wrapped_c2`, `m3_pr`, `c5_pj`, `m1_c5`, `m2_c5_handoff`, `m1_pr`, `m2_pr`, `m4_pr`, `pr_taint_dollar`, `pr_kinds`, `ca13_pj`, `wf_examples_pj`; the targets `pr_target_b`, `pr_target_f`; D-E2 (§3.4) `de2_nz1_key`, `de2_x1`, `de2_c1_must`, `de2_x2`, `de2_x3`, `de2_x4`, `de2_x4b`, `de2_x5`, `de2_x1_store`, `de2_x2_store`, `de2_x3_store`, `de2_pj_row_covered`; the application at a call (§3.5) `call_m1`, `call_x4`, `call_x3`, `call_record_at_path`; K8 in the role form `call_x4_role`, `call_excl_role`, `call_x3_role`, `call_m1_role`, `call_not_star_role` |

Model differences:

* `ApSpec.PjPr` has no layers, no field limit, no static or ZERO base, one concrete mark, and no `[any-taint]` entry.
  `readsPr` models one entry; the engine reads the PJ starts of every entry of the callee.
* `ApSpec.PjPrOps`: `pjApplies` is the condition of `Policy.ea1` without the legality test of the EA1 start (the PJ
  start is checked by `emit` itself: HC10). The PR law needs a restricted run (`ctx.run1 = false`), the plain catalog,
  and a single caller leaf (the engine applies a row to each leaf of a caller access tree).
* K8 in the role form (rev 5) is proved at a call, for one leaf and one record. The model has no loop replay or loop
  observation (the other sites of K8) and no protection mask. For a must-premise record below a STAR leaf the model
  reads the leaf in the role `SAVED_OPPOSITE` with no lane; the engine applies it as the pending-demotion lane with
  the role CURRENT. The value is the same (§3.7 R10: MEASURED, `SappY1rMustRecordTest`).
* The PR law is proved for the role parameter of `applyNew`; that the engine reads exactly the PJ links with the MAY
  form is a requirement on the code (K5, K6), checked by the proto (§10).
* `targetBind` models `applyTarget` for one member at the callee base: the selection, the layer of the binding, and the
  drop of a D sink binding; it has no join of a multi-member premise. The D-E2 checks (`de2_*`) model one caller
  leaf, one row and one entry, and give the starts by `c2Pj` and the reads by `applyNew`; the runs of §3.4.1 (which
method runs in which run, which record exists) come from the traces of §5 and the code read, not from the model.

## 13. Blind spots

| # | Item | Status |
| --- | --- | --- |
| B1 | N3 in the engine: the carrier arm read the reader, not the PJ start | INFERENCE; the proto traces it (§10, step 3) |
| B2 | HC2: a PR result D where the r43 read gave N | INFERENCE: not in the examples; counter P-5 |
| B3 | PO4-P3: every TAINT `ro` leaf lies under a FLOW entry (B24) | INFERENCE; MEASURED (carrier) on E2V1 wrapped |
| B4 | C-a (dead routes), C-b (repeats), C-c (overlap): CURRENT cases for an added fact at the entry too | design note §10.3; counters P-2..P-4 |
| B5 | the recursion: growth by one field per B/F pair | INFERENCE (as the candidates A and C); D-E4 |
| B6 | the static cell PJ-S | PROVED on the model; no engine example; D-P1 (a) |
| B7 | reports against the head: the EA1 analysis outside the entry made results that can go (HC7) | the gate (§10, step 5; D-E5) |
| B8 | the `cover_above` case gets its first JVM instances (HC9) | PROVED on the model; the proto traces PR1 and PR2 |
| B9 | HC13: r43 binds a target of the entry part as D (the EA1 start reaches it through a read from above) | INFERENCE (BR7); test M7 and the gate (§10) |
| B10 | §3.4 C4: a STAR leaf above a same-direction record, with no entry below it, reads no record of the callee in that run: C4a (a PJ record, HC14: r43 had a read) and C4b (another start, a gap of the head). Whether a route needs the read is not known | the reads PROVED (`de2_x4`, `de2_x4b`); C4b: a route needs it at the head (rev 5, T1, §3.6); C4a: OPEN (P-6a only on Conductor run 5 of the PJ proto: 10 offers, 5 leaves); D-E2 |
| B11 | §3.4 C1, C2: the PJ start holds the flows of the other starts below the leaf, so (2) loses no route | INFERENCE (C2K on locations); the proto checks that the PJ link reads no other premise (§10, step 2) |
| B12 | §3.4.3: a PJ row that leaves the index under the aligned cover (LJ5) of another start: PR finds the flow in the covering row | INFERENCE (the covering start is a PJ start of the leaf or a start at or above it; one case rests on a D PJ row); the proto checks it (§10, step 2) |
| B13 | §3.4.1: the rows of X1-X5 come from the models (`c2Pj`, `applyNew`, `alignedCovered`, `hzCoversFlow`, `targetBind`); the runs (which method runs, the order of the publications) come from the code read | the reads PROVED on the model; the runs INFERENCE; `De2ExamplesTest` (§9) |
| B14 | §3.6: K8 adds no project result; its gain is shown by tests only (T1, `OrdinaryAlignment` 165) | MEASURED (one launch per project, a loaded machine) |
| B15 | §3.6 D7, D8: the losses without the run rows below a leaf are shown in single engine runs; a lost source/sink pair over a full iteration is not shown | MEASURED (tests); the census found 0 such results on three projects |
