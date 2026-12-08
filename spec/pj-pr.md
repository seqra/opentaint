# PJ + PR: a STAR added fact above a demand entry

Status: SPEC, 8 Dec 2026, round 44 of `spec/any-kinds.md` (proposed). Branch `saloed/bidirectional`. No engine change.
This spec drops EA1 (any-kinds.md §4.4) and IA1-IA4 (§5.2), and adds PJ (C2) and PR (the read). any-kinds.md keeps
rounds 0-43 as the text of the head until the gate of §10; §9 lists the edits that move this round into it. Design,
traces and the check of the ideas of `demand-idea.md`: `docs/design/ea1-alternative-caller-side-20261208.md` (rev 2).
Lean: `spec/lean/ApSpec/PjPr.lean` (namespace `ApSpec.PjPr`, on top of `ApSpec.AnyKindsEmission`; 36 theorems) and
`spec/lean/ApSpec/PjPrOps.lean` (namespace `ApSpec.PjPrOps`, on top of `ApSpec.AnyKindsOpsExamples`; 21 theorems on
the executable operations and 26 example checks); `lake build` passes; axioms: `propext`, `Quot.sound` only (§12).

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
entry, `x.p.*/∅` at a `[wo-any]` or `[rw-any]` entry. PR lets the caller leaf read the rows of that start from above,
through the read of a saved opposite record. Its result is the result that the MAY form `x.q.[ro-any]` of the leaf gets
by the CURRENT read: the same fact, the layer D and the kind (PROVED, `pr_eq_may_form`). Each PJ start is a CURRENT C5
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
| PJ link | a pair (caller leaf, PJ start) that C2 made at one call for one entry; PR reads the rows of a PJ start only on its link |
| MAY form | `mayForm(a) = x.q.[ro-any](markA)/∅` D: the MAY fact that `a` gives on a read below it (TR1, `promotion_ro`) |
| EA1 start | the round-43 start `x.q.*(boundMark)/∅` (DROPPED) |
| carrier | the start inside the entry of the carrier arm of the design note: it equals the PJ start (§2.3) |
| N1, N2, N3 | what the next run needs from the call: a callee pair, a callee record, a caller pair (design note §5.1) |

| Label | Meaning |
| --- | --- |
| CURRENT / CHANGED / NEW | as any-kinds.md |
| DROPPED | a round-43 rule that this round removes |
| r43 | the value of round 43 (the head, EA1 + IA1-IA4) |
| PROVED / VECTOR / VERIFIED / MEASURED / INFERENCE / OPEN | as any-kinds.md; MEASURED (carrier) is a count on `proto/ea1-alt-carrier-20261208`, whose second start is the PJ start |

How to read the example tables: as any-kinds.md. The fields are words (`f`, `g`, `h`, `k`, `n`); the engine prints
numbers (design note §4). In the call examples `y` is the formal of the callee `m`, `ret` its result, `a` the formal of
the caller `k`, and `r` the local of `k` that gets the result of the call.

# Part A. The scope

## 1. Semantic scope

Blurb: this section states the major changes, the behavior that must stay, the invariants and proofs that each change
touches, and the check for hidden changes (`spec/proof-guide.md`). The user selected PJ + PR (design note D-E1 (a));
D-E2, D-E3 and D-E6 take the recommended option (a) and are OPEN for confirmation (§11).

### 1.1 Major changes

| # | Change | r43 (the head) | NEW | Invariants and proofs it touches |
| --- | --- | --- | --- | --- |
| MC1 | DROPPED: EA1 (C2, any-kinds.md §4.4; cells EA1a-EA1h) | the start `x.q.*(boundMark)/∅` above the entry; one start for every entry below; the exclusion `E` goes | none from this rule | C2K (the EA1 cell of `c2_contract_new` → `c2_contract_pj`); DK3 (`ea1_current_none` → `pj_current_none`, `pj_covered_by_current`); RD1 (`emit_new_readable` → `emit_pj_readable`); PO-E2-4 (`ea1_covers_taint_star` → `pj_covers_taint_star`, §4.3); EA-S1..S5 → PJ-S1..S6 |
| MC2 | DROPPED: IA1-IA4 (C5 and the hand-off, §5.2) | `aboveImage` in `canStoreInitial` (IA1); the premise `x.q.*/∅` kept (IA2); `byEntry.around` (IA3); the exit `x.q.*/∅` (IA4) | the CURRENT C5 image (the NF1 part), `lookupPrefixes`, the exit = the PJ start, inside the entry | IM1 (`emit_in_image_new` → `pj_in_image`, `pj_image_cur`, `canStoreInitialPj_cur`); the lookup (`image_new_around` → `pj_lookup`); F70 (`pj_exit_inside`); NZ5c (`budget_mono`, `pj_budget_gt`) |
| MC3 | NEW: PJ (C2) | — | where the EA1 condition holds: the at-entry cell of `project(e, a)` (§2) | C2K (`c2_contract_pj`), R2 (`pj_locs_inside`, `pj_locs_in_ea1`), EM1 (`em1_pj`, `em1_join_pj`), the cell (`pj_cell`, `pj_at_entry_cell`, `emitPj_on`) |
| MC4 | NEW: PR (the read, §2 of any-kinds.md) | a STAR caller leaf above a callee premise reads it only in a saved record read of the other direction (CA13) | also on a PJ link, with the read of `SAVED_OPPOSITE` (`allowStarInside`; the ABOVE clause of `callKind` and `moveKind`), in the same direction (§3) | the read (one more row source); CA13 elsewhere (`pr_elsewhere_current`, `ca13_unchanged`); the kinds (`pr_eq_may_form`, `pr_kind_eq_may_form`, `pr_call_ro`, `pr_move_ro`); `pr_needed` |

CURRENT versus NEW for each change: §2 (PJ: the cells), §3 (PR: the read and the kinds), §4 (C5 and the hand-off),
§5-§7 (the examples).

### 1.2 What stays

| # | Behavior | Why it stays | Label |
| --- | --- | --- | --- |
| U1 | every C2 cell where the EA1 condition fails: ES1, ES2, ES3, EE1, NF1, CP1, SC1, INV-F$, EX1-EX5 | `emitPj` is `emitNEW` there | PROVED `pj_off`, `emitPj_off` |
| U2 | the read of every (caller leaf, premise) pair that is not a PJ link: CA1-CA20, MV1-MV9, RX1, RX2 | PR adds a row source only on a PJ link | PROVED `pr_elsewhere_current`, `ca13_unchanged`, `ca13_pj` |
| U3 | the code of `callKind` and `moveKind` | PR uses the ABOVE clause that the `SAVED_OPPOSITE` role has now (`EdgeApplication.kt:323`, `:360`) | VERIFIED (code read, design note §10.7) |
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
| HC10 | the static base | `legalInitial` is asked for the PJ start at the entry path, not for `x.q` | a TAINT static added fact `static.C.*(markT)` above `static.C.f.[rw-any](markT)`: r43 none (the start `static.C.*(markT)` is not legal), PJ `static.C.f.*(markT)/∅` D. A new start against r43 | PROVED `pj_static`; OPEN D-P1 |
| HC11 | PO-E2-4 (§4.2.2) | the FLOW start that covers a TAINT STAR start of a TAINT-only pair is the PJ start at the FLOW entry `e'`, not `e.*/∅` | `covered(T)` holds inside `region(e')` only; the FLOW record or pair at `e'` serves the TAINT `ro` leaves (§4.3) | PROVED `taint_added_flow_cover_pj`, `pj_covers_taint_star` (with the VECTOR part); the rest INFERENCE (B24); MEASURED (carrier) on E2V1 wrapped |
| HC12 | the static carry (SC1) | `c2Pj` applies PJ to the carry entry too | the carry entry is at the path of its own added fact, so the PJ condition fails | VERIFIED (the definition of `carryEntryNew`) |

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
| PJ-S | the static base (HC10): `static.C.*(markT)` D above `static.C.f.[rw-any](markT)` | none (`legalInitial`) | **`static.C.f.*(markT)/∅` D**; FLOW: r43 `static.C.*/∅` N, NEW `static.C.f.*/∅` N | `pj_static`; OPEN D-P1 |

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
note). So the caller does not read a PJ start. PR applies the rows of a PJ start, on its link, with the read that
`SAVED_OPPOSITE` has now. The row and the leaf have the same direction, so no view and no reversal take part. Same in F
and B.

### 3.1 The rule

```
PJ link (c, j):  c = x.q.*(markA)/E a STAR caller leaf at a call, e an entry of the callee,
                 pjApplies(e, c) and j ∈ emitPJ(e, entryKind(e), c)
PR:              on a PJ link, apply each row of j with the role SAVED_OPPOSITE:
                   selects: insidePart with allowStarInside (Summary.kt:56, :58, :128)
                   the kind: the ABOVE clause of callKind and moveKind (EdgeApplication.kt:323, :360)
                 every other (caller leaf, start): the CURRENT role (CA13)
THE PR LAW:      applyPR(c, row) = applyCURRENT(mayForm(c), row)                          -- pr_eq_may_form
                 for a restricted run, a row whose premise path is q·rest with rest ≠ [], and first(rest) ∉ E
                 mayForm(c) = x.q.[ro-any](markA)/∅ D
```

The PR law says that PR is the CURRENT read of the MAY form of the leaf: the same results, the layer D, the same kind.
The parts (PROVED in `ApSpec.PjPrOps`):

| # | Part | Content | Lean |
| --- | --- | --- | --- |
| PR-L1 | the selection | the STAR leaf in the `SAVED_OPPOSITE` role and the `[any]` leaf in the CURRENT role are both in `insidePart`; neither is in `applicablePart` or `definiteMustPart` above the premise | `selects_pr`, `applicable_above`, `definite_not_must`, `inside_above_star`, `inside_above_any` |
| PR-L2 | the shape and the layer | `concat` reads only the base, the path and the mark of the leaf above the premise (`above`): the same fact, with `demand`, so the layer D | `concatProd_pr` |
| PR-L3 | the kind | the ABOVE clause gives `ro` for the STAR identity whose exclusion admits `first(rest)` in the `SAVED_OPPOSITE` role, and for `[ro-any]`; the same for each row kind | `callKind_pr`, `relPos_above` |
| PR-L4 | no key rule | the key rule (§2.3) reads only a must leaf | `keyFires_pr` |
| PR-L5 | CA13 | the CURRENT read gives a STAR leaf strictly above a premise no result | `pr_current_none` |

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
| CA13 | F, `y = w(x);` | `x.*/∅` N at the entry `a.[rw-any]` | the start `a.r.*/∅` exists (a start of another caller); it is no PJ start of `x.*/∅` | `y.[rw-any]` D from the row of `a.*` | the same | the same: `a.r.*/∅` is not read | CA13 holds | `ca13_pj`, `ca13_unchanged` |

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

## 8. Code (for the implementation proposal; no engine change in this round)

| # | Item | Head | NEW |
| --- | --- | --- | --- |
| K1 | `RestrictedInitialPolicy.emit`, the EA1 cell after `:62` | the start `x.q.*(boundMark)/∅` | `emitAdmissions(e, project(e, a), layer(a), entryInfo(e))` for each entry below the added fact; the legality as for every start |
| K2 | `FrozenDemandTrie.kt:129-133`, the DFS below a STAR added fact | kept | kept (U8) |
| K3 | `canStoreInitial` | `aboveImage` (IA1) | out |
| K4 | `DemandStore.kt:79`, `:247` | `byEntry.around` (IA3) | `lookupPrefixes` |
| K5 | `Summary.kt` `satisfyingPart` | `allowStarInside` for a `SAVED_OPPOSITE` read | also on a PJ link (the role of the application, from the inputs: HC5) |
| K6 | `EdgeApplication.kt:323`, `:360` (the ABOVE clause of `callKind`, `moveKind`) | `SAVED_OPPOSITE` | also on a PJ link (U3) |
| K7 | the hand-off, NZ5c | CURRENT code; the EA1 exit | CURRENT code; the PJ exit |

The PJ link needs no new field: at the call the engine knows the caller leaf, the start and the callee entries
(`readsPr`). The implementation can keep the link in the subscription that C2 makes for the start; that is a cache of a
function of the inputs, not a guard bit (memory rule "no new flags").

## 9. Edits to any-kinds.md when this round lands

| # | Place in any-kinds.md | Edit |
| --- | --- | --- |
| A1 | Status, "In short" | EA1 + IA1-IA4 → PJ + PR (this file) |
| A2 | §2, the read | one bullet: on a PJ link a STAR caller leaf also reads a deeper premise with the read of `SAVED_OPPOSITE` (PR, §3 here) |
| A3 | §2.1 `callKind`, `moveKind` | `cover_above`: "record views and PJ links"; the `moveKind` `ro` case: "SAVED_OPPOSITE or a PJ link"; "Does not occur: an `ro` record view, so the `cover_above` case of `callKind` has no JVM instance" → PR gives it instances (HC9); the sentence before CA1 names PR |
| A4 | §4 blurb, `emitNEW` | the first case EA1 → PJ (§2.1 here); the laws C2K, DK3, RD1, IM1 with the Lean names of §2.4 here |
| A5 | §4, the "above" rows of the two "Other positions" matrices | the NEW cells of §2.2 here; NF1f: EA1 → PJ |
| A6 | §4.2.2, the last paragraph and the E2V1 arm table | PJ in place of EA1 (§4.3, §6.2 here) |
| A7 | §4.4 | replaced by a pointer to §2 here; EAV1 stays (§7.3); EAC1-EAC10 and EAE1-EAE3 with the NEW columns of §6, §7.1 here; EAD1-EAD6 → the scope tables of §1 here |
| A8 | §5 blurb, §5.2 | IA1-IA4 go; "C5 of a PJ start is CURRENT" (§4 here) |
| A9 | §8.1, §8.5 | the rows "emission above an entry" and "demand intersection": PJ (a start inside the entry where CURRENT has none, DV-A) and the CURRENT intersection |
| A10 | §11 | `ApSpec.PjPr`, `ApSpec.PjPrOps`; the EA1 theorems of `ApSpec.AnyKindsEmission` and `ApSpec.AnyKindsOpsExamples` stay as the record of round 43 |

Tests that pin the round-43 behavior (to change in the proto, each with its reason):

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

## 10. Proto and gate plan

1. Proto `proto/ea1-pj-20261209` from the head: K1, K3-K6 of §8.
2. The unit check of §9, and the PR law on the engine: the PR result equals the CURRENT result of the MAY form on
   the M1-M4 rows.
3. Recall: `AltEa1ExamplesTest` and `Ea1RecallE2V1Test` give the NEW columns; the traces show N3 as §3.3 says.
4. The dataflow and jvm suites, with every included build (memory: the Gradle gate misses included builds); list each
   changed test and its reason.
5. Projects, paired with the head, one launch at a time: Stirling-PDF (expected: forward run 7 near the step-1 arm
   without EA1 + IA; `InviteLinkController:285` stays; `AdminLicenseController:337` goes or is traced, D-E5), Conductor
   (barriers 3-5 and runs 3-5 near the arm without EA1 + IA), OWASP (the end and 2,633 results).
6. The 4 recursive tests: compare with the candidates A and C (D-E4).
7. Counters on the proto branch only (D-E7): P-1 the PJ starts, their N and D rows, the time in their methods; P-2 the
   PJ starts that repeat a start of an earlier run (C-b); P-3 the PJ starts whose PR rows C5 of the caller drops (C-a);
   P-4 the PJ starts of an added fact that also has a start at or above them in the same callee (C-c); P-5 the PR
   results that are D where the r43 read of the EA1 row gives N (HC2). Compare P-1..P-4 with the EA1 starts of the head.

## 11. Open decisions

| # | Question | Options (recommendation first) |
| --- | --- | --- |
| D-E2 | How wide is PR? | (a) only the PJ links (this spec: CA13 holds elsewhere); (b) every premise below a STAR caller leaf (changes CA13 results) |
| D-E3 | PJh: a PJ start below an entry that already has a start for the same added fact | (a) no skip, SA decides (this spec); (b) skip when the higher start is a STAR start |
| D-E4 | The 4 recursive tests | (a) pin them again to the PJ behavior after the proto; (b) keep the r43 pins until the gate |
| D-E5 | The gate for the two extra Stirling-PDF results | (a) `InviteLinkController:285` stays, `AdminLicenseController:337` goes or is traced; (b) both as the parent |
| D-E6 | A lazy rule (idea II, or PA with the keep K1-K3) | (a) no (this spec; design note §10.4, §10.5); (b) a PA proto |
| D-E7 | The proto counters P-1..P-5 | (a) yes, on the proto branch only; (b) no |
| D-P1 | PJ-S: a TAINT static added fact above a TAINT static entry gets the PJ start where r43 has none (HC10) | (a) keep it: it is the C2K cell at the entry path, and the legality is the CURRENT legality of that start; (b) give PJ only where the EA1 start is legal (an extra condition) |
| D-P2 | When does this round move into any-kinds.md (§9)? | (a) after the proto gate of §10; (b) now |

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
| the example checks (`Ex`) | `pja_flow`, `pjb_taint`, `pjc_taint_added_flow_entry`, `pjdef_none`, `pj_other_cells_unchanged`, `m1_c2`, `m2_c2`, `m3_c2`, `m4_c2`, `m5_c2`, `pj_h`, `eac_pj`, `pj_static`, `nze6c_pj`, `e2v1_wrapped_c2`, `m3_pr`, `c5_pj`, `m1_c5`, `m2_c5_handoff`, `m1_pr`, `m2_pr`, `m4_pr`, `pr_taint_dollar`, `pr_kinds`, `ca13_pj`, `wf_examples_pj` |

Model differences:

* `ApSpec.PjPr` has no layers, no field limit, no static or ZERO base, one concrete mark, and no `[any-taint]` entry.
  `readsPr` models one entry; the engine reads the PJ starts of every entry of the callee.
* `ApSpec.PjPrOps`: `pjApplies` is the condition of `Policy.ea1` without the legality test of the EA1 start (the PJ
  start is checked by `emit` itself: HC10). The PR law needs a restricted run (`ctx.run1 = false`), the plain catalog,
  and a single caller leaf (the engine applies a row to each leaf of a caller access tree).
* The PR law is proved for the role parameter of `applyNew`; that the engine gives the role to exactly the PJ links is
  a requirement on the code (K5, K6), checked by the proto (§10).

## 13. Blind spots

| # | Item | Status |
| --- | --- | --- |
| B1 | N3 in the engine: the carrier arm read the reader, not the PJ start | INFERENCE; the proto traces it (§10, step 3) |
| B2 | HC2: a PR result D where the r43 read gave N | INFERENCE: not in the examples; counter P-5 |
| B3 | PO4-P3: every TAINT `ro` leaf lies under a FLOW entry (B24) | INFERENCE; MEASURED (carrier) on E2V1 wrapped |
| B4 | C-a (dead routes), C-b (repeats), C-c (overlap): CURRENT cases for an added fact at the entry too | design note §10.3; counters P-2..P-4 |
| B5 | the recursion: growth by one field per B/F pair | INFERENCE (as the candidates A and C); D-E4 |
| B6 | the static cell PJ-S | PROVED on the model; no engine example; D-P1 |
| B7 | reports against the head: the EA1 analysis outside the entry made results that can go (HC7) | the gate (§10, step 5; D-E5) |
| B8 | the `cover_above` case gets its first JVM instances (HC9) | PROVED on the model; the proto traces PR1 and PR2 |
