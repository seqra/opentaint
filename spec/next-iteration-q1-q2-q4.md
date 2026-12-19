# Next iteration: the loop repeat port (Q1) and focused lane canonicalization (Q2, Q4)

Status: SPEC ROUND, rev 2 (rev 1 plus the fixes of an independent accuracy review), 18 December 2026, branch
`saloed/bidirectional`. No engine code is changed.

| Item | Value |
| --- | --- |
| Code base | `662942df0` (engine code = `e0d20fe02`: summary application landed, Part V done) |
| Input | [next-iteration proposal](../docs/design/bidirectional-next-iteration-sapp-20261218.md) §Q1, §Q2, §Q4; data `C` = `/drive-testcomp/opentaint-go-rules/sapp-landing-20261217` (`C/ki1/README.md`) |
| User request (18 Dec) | a spec for Q1, Q2 and Q4. Q2 and Q4 are accepted in principle. Q1 needs soundness first: what exactly is proposed, its negative consequences, a soundness proof |
| Method | [proof-guide.md](proof-guide.md): Lean models first, counterexamples against the model and the code, semantic scope check |
| Lean | `ApSpec/LoopRepeatSignature.lean` (Q1), `ApSpec/FocusedTaintGroup.lean` (Q2), `ApSpec/FocusedFlowGroup.lean` (Q4) (§5) |
| Progress record | [design-next-iteration-q1-q2-q4-progress.md](../design-next-iteration-q1-q2-q4-progress.md) |

In short:

* **Q1 (§2): REFUTED as proposed.** K1-a ("the repeat starts are internal state; compare the enclosing results and
  the adjacent starts at the loop fixpoint") loses source/sink pairs. The repeat family is not the loop observing
  itself: it is the one-step stand-in for every effect of the next iteration, for example a sink inside the loop
  body (CEX-1). A fixpoint over the saved records cannot replace it, because the records of the start that only the
  raw word admits do not exist when the restriction runs (CEX-2). The strongest form found (V2: the repeat
  starts replaced by the transitive exits of the frozen loop-head demand rows) is PROVED sound in the model under a
  new completeness condition on the rows (S1, `T_V2`); without S1 it can lose a pair (CEX-5). In the model V2 cuts
  the KI1 words only when their sole exit is a confirmed target (§2.7 (i)); the engine cannot make that suppression
  (R-F4). The engine form V2R is not proved. INFERENCE: it keeps the KI1 words as today, because a cut is D, D is
  never promoted, and the jBaseReal KI1 words reach AL starts that are N for the raw word and D for the cut (R-F5;
  jAnyReal and Stirling-PDF are OPEN, §2.9). Recommendation: do not implement Q1. KI1 stays open (§2.9).
* **Q2 (§3): exact.** On every lane that is a fixpoint between calls (invariant F), the focused canonicalization
  gives the same lane and the same fresh parts as CURRENT (PROVED). One writer, `restoreCurrent`, can store a lane
  that is not a fixpoint (gap G1 of the prototype); the fix keeps the full form on that path.
* **Q4 (§4): exact, with corrections.** The proposal claims hold only in corrected forms: the focus is the new part
  of the whole call, by header; it widens below new `[any-taint]` leaves too; the Q2 helper cannot be reused
  unchanged. PROVED equal to CURRENT. INFERENCE: the expected gain is smaller than proposed (B10 at least about
  63 s, not 40-60 s); a census comes before the build. MEASURED (design round,
  [bidirectional-q2-q4-focus-design-20261218.md](../docs/design/bidirectional-q2-q4-focus-design-20261218.md)):
  0 differences in all shadow checks of both rules; Stirling B6 469-514 s → 62-65 s with Q2; Q4 saves 8.3 s of B8
  and 14.1 s of B10 on the same calls (`canonicalize` B10 20.5 → 6.4 s), NP 4.4 s more, I1 nothing.

## 1. Notation and scope

### 1.1 Notation

| Term | Meaning |
| --- | --- |
| run, F*k*, B*k* | One analysis run of a launch; F*k* is forward run *k*, B*k* is backward run *k*. Run 1 is the full run; runs ≥ 2 are restricted by the demand that the previous run hands off. |
| layer N, D | NORMAL: a fact that comes from a real source (forward) and can confirm a report. DEMAND: a demand fact; it reaches a sink only as a provisional result. A D fact never becomes N. |
| word | A raw loop output value, for example `x.f.g.$/T` (base `x`, fields `f`, `g`, exact tail `$`, mark `T`). |
| cut | A prefix cut of a word: `x.f.[any]/T`, layer D. The cut at budget *j* keeps the first *j* fields. |
| start | An admitted local initial of a block: a pattern and a layer (`AdmittedInitial`). |
| C2 | Start emission: the demand of a scope admits a value and emits its starts (`RestrictedInitialPolicy`). An EXACT concrete start of an N value is N; a start of a D value with a concrete mark is D (`AdmittedInitial.kt:25-30`). |
| C5 | The paired intersection of a result with the demand of the enclosing exit (`DemandStore.intersect`). |
| demand row | One frozen pair of the hand-off at a scope: entry pattern, paired exit, port (`ScopedDemandIndex`). Pairs with a ZERO or Target entry, or a ZERO exit, are control rows: they are not in `rows`/`rowPorts`, but their entries feed the C2 trie (`ControlDemand.kt:7-15`, `DemandStore.kt:465-491, 510-529`). |
| loop L, head, repeat port, leave port | A loop block; its entry; the output port back to the head; the output port to the region after the loop. |
| AL, B | The region after the loop (forward; BL backward) and the enclosing region. |
| REPEAT, ADJACENT, ENCLOSING | The observation families of the loop output restriction (§2.1). |
| confirmed, provisional | A report that an N fact confirms; a reached sink that only D facts reach (published at a RUN_LIMIT end). |
| pair | A source/sink pair of a report. |
| FL | The field limit of the run. |
| INFERENCE | A statement that no measurement and no proof supports. |

### 1.2 Labels

| Label | Meaning |
| --- | --- |
| CURRENT | as the code base (code cited) |
| NEW | new in this spec |
| REFUTED | a proposed rule that loses a pair or a confirmed report (a counterexample exists) |
| PROVED / VECTOR / MEASURED / VERIFIED / OPEN | a Lean theorem / a Lean counterexample / a count on a native prototype / a code read / not known |

### 1.3 Semantic scope

| Part | Selected major semantic change | Affected invariants and proofs |
| --- | --- | --- |
| Q1 | None is selected. Every studied form changes the loop output restriction (the REPEAT family, §2.4). None passes the soundness check with an effect on KI1, so this spec selects none | (if a form were selected) LFDC §6 ("the third check is required") and §8 (the reason), its proof dossier §4 item 3, `Restriction.lean` (observer completeness), `Feedback.lean` (the §8 case) |
| Q2 | None. The work of one `TaintGroup.addAll` call changes; the stored lanes and the fresh parts do not (§3.6) | invariant F of `TaintGroup` (NEW text, CURRENT behavior) |
| Q4 | None. The work of one `FlowGroup.addAll` call changes; the stored lists and the new parts do not (§4.7) | invariant F of `FlowGroup`: its comment must name `kindJoin` (CURRENT behavior) |

Unchanged behavior: field transfer, premise matching, C2, C5, layers, marks, kinds, sources and sinks, the rule
steps of both groups, the FL+1 caps, the hand-off, the driver, the reports and the trace build. LFDC = 
[loop-fragments-and-demand-collapse.md](loop-fragments-and-demand-collapse.md).

Hidden-change check: §3.6 (Q2) and §4.7 (Q4) check data-class equality and hashing, memo keys, node and row
identity, the interner and cancellation. Q1 changes nothing.

## 2. Q1: the loop must not observe its own repeat port (KI1)

This part defines what Q1 can mean, shows which forms lose results, proves the sound forms in a model, and checks
them against the code. Sources: the code study (§2.1-§2.3), the Lean model `ApSpec/LoopRepeatSignature.lean`
(§2.6-§2.7) and an adversarial review of the best form against the code (§2.5, rows R-F*).

### 2.1 CURRENT: the loop output restriction

`MethodBlockRuntime.onApplied` (`:506-541`) calls `LoopOutputRestriction.restrict` for each applied loop-body
relation and its actual exit. `restrict` bypasses run 1, Reach values and rows that do not grow (`:97-107`).
`restrictScalar` (`:109-136`): baseline = `observe(raw)`; an empty baseline drops the value; else the cuts at budgets
1, 2, …, depth − 1 are tried, shortest first; the first cut with an equal observation replaces the raw word (it
must be D, `:131`); else the raw word stays.

| Family | What it computes | Code |
| --- | --- | --- |
| ADJACENT | the C2 starts that AL admits for the value, per AL input scope, with layers | `MethodBlockRuntime.kt:757-772, 794-796` |
| ENCLOSING, data | the value composed with each saved AL record, then C5 against the demand of B at that port; each member keeps pattern, layer and protection | `:782-784`; `LoopConsumerObservation.kt:58-75, 88-103` |
| ENCLOSING, targets | the saved AL NormalTargets (forward only, N arm only, not when a saved target with that id exists at the enclosing scope for the same original) and the DemandTargets that the enclosing demand accepts | `:785-791`; `LoopConsumerObservation.kt:76-83, 104-113` |
| REPEAT | the C2 starts that the loop's own repeat scopes admit for the value, with layers | `:764, 766, 797-798` |
| LABELLED | ADJACENT ∪ REPEAT with scope and family labels; also the expected descriptors of the probe | `LoopQueryScratch.kt:55-63, 96-127` |

Facts of the code (VERIFIED):

| Fact | Evidence |
| --- | --- |
| Every input of the observation is frozen for the run: the records view, the demand snapshot, the NormalTargets of the barrier. The decision is a pure function of (scope, loop, original, value) | `RunConfig.kt:13, 17, 28, 32`; `RecordStore.kt:213-219`; `DemandStore.kt:9`; `IterationDriver.kt:115-120` |
| The observation looks one step ahead. It runs no rule, no subscription, no source hook, no static effect | `LoopOutputRestriction.kt:8-11`; MOLB §7 |
| `observe` ignores its `exit` argument: a word gets the same decision at the repeat port and at the leave port | `MethodBlockRuntime.kt:753-808` |
| A cut is D, and a D value with a concrete mark admits only D starts. So an N word for which any family emits an EXACT concrete N start is never cut | `AdmittedInitial.kt:25-30` |
| `offerChild` replays the saved loop records on the value before C2, and returns on an empty C2 | `MethodBlockRuntime.kt:331-334` |

MOLB = [method-owned-loop-blocks.md](method-owned-loop-blocks.md).

### 2.2 KI1 in the code

The trigger (reconstructed from the code and the growth samples `C/ki1/tests/landing-j`; not logged as one
record):

| Item | Value |
| --- | --- |
| Raw word `w` | `var(21).String#bytes.Matcher#input.$(T1)/N` (depth 2), made from `var(23).Matcher#input.$(T1)/N` by the saved record `var(23).* → var(21).String#bytes.*` |
| Only proper cut `c` | `var(21).String#bytes.[any](T1)/D` |
| The repeat-scope demand entries | `var(21).String#bytes.[any](T1)` and `var(21).[any](T1)` |
| REPEAT(`w`) | `var(21).String#bytes.Matcher#input.$(T1)` N (an `[any]` entry exactly one field above an EXACT word gives an EXACT start, `RestrictedInitialPolicy.kt:44-48`) and `var(21).String#bytes.*(T1)` D |
| REPEAT(`c`) | `var(21).String#bytes.*(T1)` D only |
| Decision | the observations differ in one N start, so `w` stays raw (logged class `repeat.cutSubset DN>D`) |
| Next word | `replaySaved` applies the saved loop records to the kept `w` itself; the N start is only the reason why `w` is kept |

Counts: kept raw N words 302 / 1,056 / 3,588 in jAnyReal F5 / F7 / F9 (×3.4 per forward run); at F11 9,212 kept N
words differ in the repeat family only. No kept word with a full trial differs in ADJACENT or ENCLOSING at one step. The
probe-rejected kept words (N: 835 at F9, 2,978 at F11) do not record the family: the cut admits a start (ADJACENT
or REPEAT) that the baseline does not have (`C/ki1/README.md` §2.5). Both unit tests confirm their single finding in run 1; all later KI1 work there changes no result.

### 2.3 What the REPEAT family protects

The invariant of the current rule: if the cut admits the same starts (patterns and layers) at the repeat port as
the raw word, the next iteration runs the same block-local code (MOLB §6: a block runs from its admitted starts; the
value meets the body only at the boundary). So one step is enough. The family is the stand-in for every effect of
the next iteration:

| # | Effect of a later iteration | Seen by another family? | Seen by K1-a as worded? |
| --- | --- | --- | --- |
| 1 | A sink in the loop body (LFDC §8) | no | no |
| 2 | A call in the body: callee starts, PJ starts, a sink in the callee (it returns as a Target) | no | no (the callee Targets of a new start do not exist at query time) |
| 3 | A static write in the body | at the leave port, if a saved AL record carries it | at the fixpoint, if the saved records describe the write for that word |
| 4 | An inner loop (for the outer loop) | no | only by nested fixpoints |
| 5 | The same in the backward direction (BL, reversed re-entry) | no | no |
| 6 | A saved NormalTarget of the loop scope fired on the value | no (pre-existing gap: no family reads it) | no |

### 2.4 What Q1 can mean: the forms

The proposal says "a cut is good when the loop, started from the cut and run to its fixpoint, gives the same
enclosing results and the same adjacent starts as the loop started from the raw word". The forms below are the
readings of this sentence and their repairs. Each uses the CURRENT search (drop on empty, first equal cut, raw
fallback); only the REPEAT family changes.

| Form | REPEAT family replaced by | Sound? | Cost | Effect on KI1 |
| --- | --- | --- | --- | --- |
| CUR (CURRENT) | — | PROVED in the model (`T_CUR`) against the gated reference, with no completeness assumption on the rows. Property (b) uses A4 (each start has the value layer); the engine CUR does not satisfy (b) (§2.6) | today | the growth |
| K1L (K1-a, literal) | nothing: ADJACENT and ENCLOSING of the value | REFUTED: CEX-1 loses the pair | lower | cuts the KI1 words, and loses pairs |
| K1S (read-only fixpoint) | ADJACENT and ENCLOSING over the closure of the value under the saved loop records, plus the saved loop NormalTargets | REFUTED: CEX-2 loses the pair; CEX-2b turns a confirmed report into a provisional one | the closure is the KI1 enumeration itself, per query (§2.8) | — |
| K1F (live fixpoint) | the same over a speculative run of the loop with rules, calls and statics | sound only if it executes what a real run would; it breaks the read-only contract (`LoopOutputRestriction.kt:8-11`, MOLB §7) | the KI1 enumeration per trial | — |
| V2N (row signature, one step) | for each start through its demand row: the external observation of the row's own exit, with the start layer | REFUTED: CEX-3 | one pass over the rows per run | — |
| V2 (row signature, transitive) | the same through repeat-port exits, transitively (least fixpoint over the rows), plus the saved loop NormalTargets | PROVED in the model under S1 (exit-complete rows) and an INT-closed row table (`T_V2`), without the saved loop NormalTargets (A13); CEX-5 when S1 fails | one pass over the rows per run, then a C2 query per trial | in the model, none where a deep word reaches an unconfirmed or data exit (§2.7) |
| V2R (V2 with the review repairs R-F1 to R-F6) | as V2, plus: control rows read as exits (R-F1); closure over C5 images, at the scope of the exit's own port (R-F2); a start without a recorded path stays itself, and no drop while C2 at R admits the value (R-F3); no suppression of row targets (R-F4); item layer = start layer ⊔ value layer (R-F6) | not proved (not modeled). INFERENCE: the repairs close the loss direction of R-F1 to R-F3; a cut can still move an unrecorded N effect to D (a delay that can cross the last run), and the D-word drift of R-F7 stays | as V2, plus provenance from start to rows (not stored today) | INFERENCE, about zero (R-F5): it keeps the jBaseReal words; jAnyReal words with a STAR AL image can be cut; Stirling-PDF OPEN |

Definitions for V2 (as studied). For each loop L and repeat scope R, over the frozen rows of R: a row is EXT-T (its
exit is a sink or a ZERO control), EXT-L (a data exit at a leave port or a B port) or INT (a data exit at a repeat
port of L). `Ext*(row)` = its own exit if EXT; for an INT row, the `Ext*` of every row of R whose entry C2 admits
the INT exit, transitively. `RowObs(v)` = the union, over the starts `s` that C2 at R admits for `v` through the
row `ρ`, of `ExtObs(x, layer(s))` for `x ∈ Ext*(ρ)`. `ExtObs` maps an EXT-T exit to a target item with the layer,
and an EXT-L exit to the item of each after consumer with the layer that C5 would give. REPEAT is removed from
LABELLED and from the probe.

### 2.5 Counterexamples

One statement per row. "Previous run" is the same-direction run before, with a field limit one or two fields
smaller.

**CEX-1: a sink in the body, reached in a later iteration** (Lean VECTOR `cex1_K1L_loses`, `cex1_V2N_loses`;
`cex1_CUR_keeps`, `cex1_V2_keeps`). Forward run, FL = 3.

| # | Statement | Facts |
| --- | --- | --- |
| 0 | `m(x)` | start `x.$/T`, N, from the caller |
| 1 | `L: if (!again()) goto 7` | loop head |
| 2 | `t = x.a` | |
| 3 | `u = t.a` | |
| 4 | `v = u.a` | |
| 5 | `sinkT(v)` | hit when `x` = `x.a.a.a` (iteration 4) |
| 6 | `y = new N(); y.a = x; x = y; goto 1` | the body grows: `x.* → x.a.*` (DATA premise; the ZERO bypass does not apply) |
| 7 | `return` | `x` is dead after the loop |

| Form | Repeat-port output `x.a.$/N` | Result |
| --- | --- | --- |
| CUR | REPEAT admits `x.a.$` N; the cut admits only D starts; kept | iteration 4 hits the sink in N: confirmed |
| K1L | ADJACENT = ENCLOSING = ∅ (`x` is dead): empty baseline, dropped | the pair is lost |
| V2N | the start has only an INT row: empty | the pair is lost |
| V2 | INT → INT → EXT-T: an N item; the cut has a D item | kept: confirmed |

**CEX-2: a read-only fixpoint misses the effect of a new start** (VECTOR `cex2_K1S_loses`, `cex2b_K1S_demotes`).
The same program. In the previous run (FL = 2) the field limit turned the word `x.a.a.a.$` into `x.a.a.[any]/D`;
that D iteration reached statement 5 in D. A D value persists no native record (DRSR §7.1), a NormalTarget needs an
N arm (`LocalRelationApplication.kt:150`), and the D arm makes only a DemandTarget
(`RunMethodLocalServices.kt:319-328`). So no saved record or saved target describes the N hit. K1S sees an empty
closure observation and drops the word: the pair is lost. CEX-2b adds a leave route `x.* → z.*` and a data result
`z.[any]` at B with budget 0, which gives D to every leave value below `z` with a field: both the word and its cut
now observe {(that data result, D)}, K1S cuts, and the report goes from confirmed to provisional. So "keep raw on an empty observation" does not repair K1S. DRSR =
[demand-relative-summary-restriction.md](demand-relative-summary-restriction.md).

**CEX-3: an in-loop exit behind an INT row** (VECTOR `cex3_V2N_loses`; `cex3_V2_keeps`).

| # | Statement | Facts |
| --- | --- | --- |
| 1 | `L: if (!again()) goto 5` | |
| 2 | `sinkT(y)` | hit at iteration 4 |
| 3 | `y = x.a.a` | shrinking: bypasses the gate |
| 4 | `x = wrap(x); goto 1` | grows: `x.* → x.a.*` |
| 5 | `return` | `x`, `y` dead |

Every start of the repeat outputs has only INT rows: `x.a.$` → `x.a.a.$`, `x.a.a.[any]`; `x.a.a.$` → `y.$`,
`y.[any]` at the repeat port. V2N sees nothing and drops the first output `x.a.$`; V2 follows INT → INT → EXT-T and
keeps it.

**CEX-4: the exit pattern must not be read as a value** (VECTOR `cex4_naive_demotes`; `cex4_V2_keeps`). An EXT-L
exit `ret.[any]` read as a value gives D at C5. Then an N word and its cut both sign {(data result, D)}, the cut is
taken, and the N data result at B becomes D. `ExtObs` must give N when some member of the exit pattern fits the C5
budget.

**CEX-5: rows without the field-limit preimage** (VECTOR `cex5_V2_loses`, `cex5_not_S1`; `cex5_CUR_keeps`). FL = 2,
body `x.* → x.a.*`, an in-loop sink at `x.a.a.c.$` (target T) and a sink at `x.[any]` (target U, confirmed). If the
rows for T are the exact backward chain and ignore the field limit (`x.c.$`, `x.a.c.$`, `x.a.a.c.$`), the only row
that admits `x.a.$` is the U row, whose N item is suppressed. V2 drops `x.a.$`; the reference reaches T in D through
`x.a.a.[any]/D`. CUR keeps it (REPEAT is not empty). With the rows of the computed pullback (which include
`x.a.a.[any]`), V2 keeps it (`cex5P_V2_keeps`). So V2 needs exit-complete rows for the current field limit; CUR
needs no such condition against the gated reference.

**Review findings against the code (R-F*)** (adversarial review of V2; file:line evidence; not in the model):

| # | Finding | Effect | Repair (V2R) |
| --- | --- | --- | --- |
| R-F1 | The in-loop sink pairs have a ZERO end, so they are control rows, not `rows`; `rowPorts` lists DATA/DATA rows only. Their entries still feed C2 (`DemandStore.kt:465-491, 510-529, 555-559`) | V2 as worded drops the CEX-1 word: the pair is lost | read the control rows as EXT-T exits |
| R-F2 | C2 admits no entry below a STAR fact unless the actual has an ANY or ANY_TAINT tail (`RestrictedInitialPolicy.kt:53-62`), but the real C5 output at an INT exit is depth + 1 with an `[any]` tail (`DemandStore.kt:265`). So the closure misses the row that made each STAR INT exit | V2 can drop a word that CUR keeps (lost D chain: provisional reach, sink seed, hand-off); without the REPEAT probe it can accept a cut whose new D starts run (an added result) | close over C5 images; use the scope of the exit's own port |
| R-F3 | Rows record why a start was admitted, not what it does: NormalTargets need no row (`BlockRunState.kt:125`); sink seeds come only from D arms (`RunMethodLocalServices.kt:319-328`); the hand-off drops N data edges (`Demand.kt:142-146`); B2 virtual static entries have no row (`DemandStore.kt:162-183`); ports can be discovery ports, normal-exit ids or ROOT_EXIT; C5 pairs a start with more rows than C2 credits | the condition that V2 needs, S2 (every result-changing effect of a start shows as an EXT exit of its rows), is false in the code; a backward case can lose a per-run source seed (INFERENCE: needs one inferred row) | a start with any unrecorded path stays itself in the signature; never drop while C2 at R is not empty |
| R-F4 | ZERO exits carry no report id (`HandoffCompactor.kt:111-137`) | a "confirmed target" suppression of row items cannot be done; any stand-in hides an unconfirmed second sink on the same chain (confirmed → provisional) | never suppress row targets; suppress only saved loop-scope and AL NormalTargets |
| R-F5 | The exits of the extra N start lead to AL, whose C2 admits them; an EXACT concrete AL image is N for the raw word and D for the cut (`AdmittedInitial.kt:28-29`) | V2R keeps the jBaseReal KI1 words exactly as CUR (the AL entry is the base EXACT). jAnyReal: the same when the AL image is EXACT (`RestrictedInitialPolicy.kt:44-50, 33-38`); a STAR image is D for both, and V2 can cut. Stirling-PDF: also `ret` data under caller demand (INFERENCE) | — |
| R-F6 | FLOW and CP1-companion starts are N even for a D value (`AdmittedInitial.kt:27`, `RestrictedInitialPolicy.kt:125`), but their effect has the value's layer | a wrong item layer can equate an N word and its cut (shared with CUR) | item layer = start layer ⊔ value layer |
| R-F7 | V2 decides D words too (Conductor B4: 5.68 M D queries, 3.31 M kept raw, against 0.19 M N) | more cuts add D hand-off rows; more drops remove seeds; the provisional or confirmed set of a later run can change | — |
| R-F8 | The probe must lose its REPEAT consumers, not only the descriptors (`MethodBlockRuntime.kt:773-779`); the C2 query at R stays, per trial; start-to-row provenance does not exist (the C2 trie holds joined entries) | cost | — |
| R-F9 | `observe` is already a pure function of frozen inputs; the KI1 order split is which words are offered (lane arrival, `C/ki1/README.md` §2.6) | no effect on the order dependence | — |

### 2.6 Soundness results (Lean, `ApSpec/LoopRepeatSignature.lean`)

The model: one loop, one forward run, frozen inputs. A value is (path, exact or `[any]`, N or D). The body is a list
of rules applied to the head value (`x.α.* → x.β.*` at the repeat or leave port, and in-loop sinks). C2 admits a
value when it meets a row entry. The field limit turns a longer output into its prefix, `[any]`, D. After the loop:
sinks in AL and data results at B (C5: N if the value is N, exact and within the budget). The reference run has no
loop output restriction and the same C2 gate. Reports are (target, layer); NewN = the N reports of targets that are
not confirmed. The header of the file lists 13 abstraction steps (A1-A13).

| Theorem | Statement |
| --- | --- |
| `gate_sound` | An output gate that (G1) covers the raw value, (G2) drops only values whose future has no hit of an unconfirmed target, and (G3) keeps raw every value whose future has a NewN report, satisfies property (a): a report of every reference pair with an unconfirmed target is kept, and property (b): every NewN report is kept |
| `restrict_gateOK` | The first-safe-cut restriction satisfies G1-G3 when the observation is drop-complete (empty ⇒ no unconfirmed hit in the future), N-complete (NewN in the future ⇒ an N item) and D values observe only D items |
| `T_CUR` | CUR satisfies both properties, with no completeness assumption: REPEAT is the C2 gate itself, so a value that it drops does nothing in the gated reference either. The reference has the same C2 gate, so `T_CUR` says nothing about chains that C2 itself loses. Property (b) uses A4: with engine start layers (a STAR start of an N word is D) and with record sharing, the engine CUR moves some N reports to D (the accepted delay) |
| `S1`, `S1_gate_complete` | S1: for every head value and every chain from it in the ungated run (`Reach S false`) to an external hit (an in-loop sink, possibly later, or a leave value that hits an after consumer), some row admits the value and has a transitive exit that describes the hit. Under S1 the C2 gate loses no chain |
| `backClosed_S1`, `S1_coarsen` | A decidable certificate (backward closure, with the read-from-above and the field-limit preimages) implies S1; `pullbackRows` computes such rows. Coarser rows keep S1 |
| `T_V2` | S1 and a row table closed under INT edges ⇒ V2 satisfies both properties |
| `T_V2_coarser` | If CUR drops, V2 drops; every cut depth that CUR accepts, V2 accepts; V2's first accepted depth is not deeper |
| VECTORs | `cex1_K1L_loses`, `cex1_V2N_loses`, `cex2_K1S_loses`, `cex2b_K1S_demotes`, `cex3_V2N_loses`, `cex4_naive_demotes`, `cex5_V2_loses` (§2.5) |

Why "D is sticky" bounds the forms: a cut is D, a D value admits only D concrete starts, and no operation promotes
D to N (DRSR §5.3; `restricted_normal_requires_raw` in the LFDC model). G3 is a sufficient condition (`gate_sound`),
not a proved necessary one. In the model, a form that cuts a word whose future has a NewN report keeps that report N
only when another N route reaches it. So a form can gain over CUR only on words whose whole future reaches no
layer-sensitive consumer, reaches only confirmed targets, or reaches each of its NewN reports also through another
N route (INFERENCE: not proved). This bound is for property (b) of the model. The engine CUR does not satisfy (b)
(A4 and record sharing, see below): it already moves some N reports to D (the accepted delay).

Not in the model (each can change the verdict): the engine start layer (a STAR start of an N word is D: the model
gives every start the value layer, so its CUR never cuts an admitted N word); composition with publications of
starts that other values admitted (the engine CUR can already move N to D there: a delay); calls; nested loops; the
backward direction; several runs (whether the frozen rows contain the field-limit preimage, CEX-5); ND premises,
FLOW marks, statics, protection; the saved NormalTargets of the loop scope (A13: V2 and K1S of §2.4 add them, the
model does not); the AL C2 family and the saved AL records (A7: folded into the after consumers, so R-F5 is outside
the model); the closedness of the row table and `backClosed` (checked per example, not for every row set); the
probe.

### 2.7 The KI1 shape in the model

Body `x.* → x.f.*` (repeat), `x.* → ret.*` (leave), FL = 4. Counts are head values. The V2 counts, the (i) CUR count and (iii-b)
are Lean theorems (`ki1*`); the CUR counts of (ii), (iii) and (iv) are evaluated values (`#eval`), not theorems.

| Case | CUR | V2 | Note |
| --- | --- | --- | --- |
| (i) AL sink `ret.[any]`, target confirmed | 6 (grows to FL) | 1 | V2 drops the N words: their only exit is a suppressed confirmed hit (`ki1i_CUR_heads`, `ki1i_V2_heads`, `ki1i_reports`). In the engine this needs a report id on the row exit, which does not exist (R-F4) |
| (ii) target not confirmed | 6 | 6 | required by `T_V2` (`ki1ii_V2_heads`) |
| (iii) data result `ret.[any]` at B, budget 1 | 6 | 6 | the exit has members within the budget, so every N start signs (data, N) (`ki1iii_V2_heads`) |
| (iii-b) one exact B pattern per depth, FL = 3, 18 pullback rows | 5 | 5 | still no cut (`ki1iiib_counts`) |
| (iii-c) exact-only rows (not backward closed: `T_V2` does not apply) | — | 3 | V2 cuts and the reports equal the reference here; evidence only (`ki1iiic_facts`) |
| (iv) confirmed `ret.[any]` plus an unconfirmed `ret.f.f.$` | 6 | 6 | one shallow unconfirmed exit keeps every N word (`ki1iv_V2_heads`) |

Together with R-F5 (a code read; the census of D-Q1 (b) is not run): the jBaseReal KI1 words reach an EXACT AL
start, N for the raw word and D for the cut, so V2R keeps them. For jAnyReal the AL entry is `[any]`: the AL image is
EXACT (no effect) only when the word is EXACT at the entry or one field below; else it is STAR, D for both, and V2
can cut. For Stirling-PDF, `ret` data in N under caller demand is INFERENCE. So V2 and V2R keep the jBaseReal words;
for jAnyReal and Stirling-PDF the effect is OPEN (§2.9).

### 2.8 Negative consequences

| # | Consequence | Forms | Evidence |
| --- | --- | --- | --- |
| 1 | Lost source/sink pairs | K1L, K1S, V2N; V2 when the rows are not exit-complete | CEX-1, CEX-2, CEX-3, CEX-5, R-F1, R-F2 |
| 2 | A confirmed report becomes provisional | K1S; a naive `ExtObs`; any suppression of row targets | CEX-2b, CEX-4, R-F4 |
| 3 | An added result | V2 without the REPEAT probe (new D starts of an accepted cut run) | R-F2 |
| 4 | Result drift through D words: more cuts add D hand-off rows, more drops remove seeds, later runs differ | V2, V2R | R-F7 |
| 5 | Cost: the closure of the raw word under the saved loop records is the KI1 enumeration itself. INFERENCE (unit F9: about 15 µs per application, 4.6 applications per word): about 15 s × closure size per run, against about 5 s of loop work today; Conductor B4 about 1.0 M distinct contexts | K1S, K1F | `C/ki1` counters |
| 6 | Cost: start-to-row provenance (not stored today), a C2 query at R per trial, a cache per (scope, original, exit, layer); the probe must lose its REPEAT consumers, not only the descriptors (`MethodBlockRuntime.kt:773-779`) | V2, V2R | R-F8 |
| 7 | Contract changes: the read-only contract of the restriction; LFDC §1 item 2 and §6 (no separate NORMAL reachability service); LFDC §6 ("the third check is required"), §8 and its proofs | K1F; K1S; V2, V2R | — |
| 8 | A new proof obligation: exit completeness of the frozen rows for the current field limit (CUR needs none against the gated reference) | V2, V2R | CEX-5, `T_V2` |
| 9 | No effect on the order dependence of KI1: `observe` is already pure; the split is which words are fresh in the lane | all | R-F9; `C/ki1/README.md` §2.6 |
| 10 | No effect on the jBaseReal KI1 words; jAnyReal (STAR AL images) and Stirling-PDF are OPEN (D-Q1 (b)) | V2, V2R | §2.7, R-F5 |

### 2.9 Verdict and what stays open

* K1-a as proposed is REFUTED. Its best form V2 is PROVED in the model under a new, sufficient condition (S1); the
  engine form V2R is not proved. In the model V2 removes the KI1 growth only when every exit is a confirmed target
  (§2.7 (i)), a suppression the engine cannot make (R-F4). The code read expects V2R to keep the jBaseReal words
  (R-F5). Both add the risks 4, 6, 7 and 8 above. This spec selects no Q1 rule.
* The OPEN point that could change the verdict: start layers that are D for an N word. In the engine a STAR start
  of an N word is D (§2.6), so V2 could cut the case (iii) words and the jAnyReal words whose AL image is STAR
  (R-F5). Closing it needs a start-level model and a proto census:
  for the kept N words of jAnyReal, jBaseReal and Stirling F5/F7, the exits of the extra N start, the AL image tail
  of each, and whether `ExtObs(x, N) = ExtObs(x, D)` (decision D-Q1).
* KI1 itself stays open (spec [summary-application.md](summary-application.md) §8.1). Facts for the next design
  round (INFERENCE where marked):
  * The order split shows first in F5 (B4 is equal in both orders). In the completing order the loop offers no
    EXACT leaf in F5 (sampled fresh premises `arg(0).ANY_TAINT(*)`, `arg(0).ANY_TAINT(T91)`); in the stalling order
    F5 has 1,365 distinct EXACT N leaves (sampled premises `arg(0).EXACT(T91)`, `arg(0).EXACT(*)`)
    (`C/ki1/README.md` §2.6). INFERENCE: the cause is the arrival order at the loop lanes (the lane store); a
    covering value arrives under another premise, so it does not cover the EXACT words.
  * The trigger cell is C2: an `[any]` entry exactly one field above an EXACT N word gives a word-specific EXACT N
    start (`RestrictedInitialPolicy.kt:44-48`). A change there changes the start form (as K1-b and LB1; LB1 was
    rejected because it hid the trigger).
  * INFERENCE (`C/ki1/README.md` §6.1): Q2 makes each KI1 step 2-3 times cheaper; it does not stop the growth
    (about ×3.4 per forward run).
  * D-3 of the proposal (publish the reached entries at a TIMEOUT end) restores the 3 provisional results of a
    stalled launch; it changes the reports.
* Side findings (VERIFIED), for other items of the proposal:
  * Q3 OM-b needs no version key: the observation reads only frozen inputs (`C/ki1/README.md` §6.3 says the views
    read live rows; the code does not).
  * Pre-existing gaps of CUR: no family reads the saved NormalTargets of the loop scope (they fire on the raw N word
    and never on the D cut, `MethodBlockRuntime.kt:424-425`); `observe` ignores the actual port.

## 3. Q2: focused lane canonicalization in `TaintGroup.addAll`

This part makes one `TaintGroup.addAll` call cost in proportion to the packet, not to the lane. It changes no rule.
After each call the stored lane and the fresh parts are the same as CURRENT, on every lane that satisfies invariant
F. One writer can break F (gap G1, §3.4); the fix keeps the full form on that path.

Lean: `spec/lean/ApSpec/FocusedTaintGroup.lean` (53 theorems, 19 `decide` examples). Prototype: `d8b5a48d4` on
`proto/sapp-ki1-l1-20261218` (mode `ki1Focus=off|on|shadow`). Line numbers are HEAD lines (`ap/Groups.kt`,
`ap/TrieOps.kt`) unless a row says "proto".

### 3.1 Terms of this part

| Term | Meaning |
| --- | --- |
| lane | One list `trees[lane(t)]` of a `TaintGroup`: the trees of one layer and one protection class (`Groups.kt:259-260`). |
| tree, header | One `TaintTree` of a lane. Its header is (tail, kind, exclusion `E`), as `sameHeader` compares it (`:298-299`). |
| atom `(p, m)` | The mark `m` in the leaf at the path `p`. `x.f.g:7` is the exact mark 7 at `f.g`; `x.f.[any]7` is the any mark 7 at `f`. A tree is the set of its atoms (`TrieNode.equals`, `Trie.kt:79-101`). |
| packet | One membership packet that `addAll` merges into its lane (`Groups.kt:278-280`). |
| cover | An atom `(q, a)` of a stored tree removes the atom `(p, b)` of another tree in `subtractSubsumed` (`:432-452`). |
| compaction | `subtract(T, T)` of an RW `[any]` or `[any-taint]` tree (`:333-342`): an atom of the tree removes another atom of the same tree. |
| pass | The compaction of every tree, then the sweep: in reversed order, each tree loses the atoms that the other trees cover; an empty tree goes (`:330-349`). |
| rule step | The first of `mergeEqualHeaders`, `kindJoin`, `mergeSpanExclusions`, `fillMustHole` that changes the list (`:329`). |
| fixpoint | A list where no rule step applies and a pass changes nothing. |
| F | Invariant F: between two calls, each stored lane is a fixpoint. |
| focus of a packet | The paths at or above a path of the packet, and every path below a packet atom with an any mark. Example: the packet `{x.f.g:7, x.h.[any]8}` has the focus `x`, `x.f`, `x.f.g`, `x.h` and all paths below `x.h`; `x.f.k`, `x.g` and `x.f.g.k` are off the focus. |
| fresh parts | The list that `addAll` returns: each tree of the new lane minus the old tree with the same header (`:287-292`). The caller offers them (`Entry.addCompletion` → `offerChild`). |

### 3.2 CURRENT and NEW

```text
CURRENT (Groups.kt:275-352)                    NEW (the landed form of d8b5a48d4)
addAll(t):                                     addAll(t):
  for P in membershipPackets(t):                 for P in membershipPackets(t):
    list = copy(lane(P)); before = copy             list = copy(lane(P)); before = copy
    if !mergeHeader(list, P): continue              if !mergeHeader(list, P): continue
    canonicalize(list)                              canonicalize(list, focus = P.root)          // N1
    lane(P) = list                                  lane(P) = list
    result += freshParts(list, before)              result += freshParts(list, before)
canonicalize(list):                            canonicalize(list, focus):
  loop:                                          loop:
    if ruleStep(list): continue                     if ruleStep(list): focus = FULL; continue  // N2
    for T in list, T RW [any] or [any-taint]:       for T in list, T RW [any] or [any-taint]:
      T = subtract(T, T)                              T = subtractFocused(T, T, focus)         // N3
    for T in list, reversed:                        for T in list, reversed:
      T = subtractSubsumed(T, others)                 T = subtractSubsumed(T, others, focus)   // N3
    if nothing changed: return                      if nothing changed: return
```

| Row | Label | Change |
| --- | --- | --- |
| N1 | NEW | The first focus of a call is the root of the packet before the merge (proto `Groups.kt:290`). The same focus serves every tree of the lane, also the trees of other headers. |
| N2 | NEW | A rule step sets the focus to FULL for the rest of the call (proto `Groups.kt:349-352`). |
| N3 | NEW | `subtractFocused(node, stored, above, focus, …)` (proto `TrieOps.kt:520-560`). FULL calls `subtract`. Else it walks only the target nodes on the focus; a node off the focus is returned unchanged with its subtree. The stored trie is not restricted. Below a focus node whose leaf has an any mark, the focus is FULL. |
| N4 | NEW | The landed form has no mode property, no counter and no `Ki1Focus` object. The shadow comparison becomes a test-only assertion (§3.8). |
| N5 | NEW | A lane that `restoreCurrent` wrote uses the FULL focus (fix of G1, decision D-Q2a). |
| — | CURRENT | `mergeHeader`, the fresh parts, the rule steps, `packet` and its header normalization (`:301-307`, `admittedTree` `:246-255`) do not change. |

### 3.3 Why the focus is enough

The proof has three steps (Lean names in brackets).

1. Merge [`inv_merge`]. Take a canonical lane and a packet. After the merge, no atom off the focus is covered or
   compacted. An atom off the focus is an old atom. No old atom covered it, because the lane was a fixpoint. A
   packet atom `(q, a)` covers `(p, b)` only with `q = p` (then `p` is on the focus) or with `q` strictly above `p`
   and an any mark `a` (then `p` is below an any atom of the packet, so it is on the focus).
2. Step [`subStep_eq`, `compactAll_eq`, `sweep_eq`]. A test of an atom off the focus gives "not covered" in the full
   form too. So the focused step removes the same atoms.
3. The step keeps the invariant [`inv_shrink`]. A step only removes atoms, and a cover is monotone in the stored
   atoms. When a tree loses its last any mark, `packet` changes its header; its covers do not read the header (laws
   L5, L6) and it compacts nothing (L4).

Then [`pass_eq`, `pass_inv`, `canon_eq`] follow by induction. After a rule step both forms are FULL [`canon_widen`].

Laws of the parameters (`Laws`; proved for the exact/any rules transcribed from the code: `laws_K`):

| Law | Statement | Code |
| --- | --- | --- |
| L1 | A cover goes down only: `(q, a)` covers `(p, b)` ⇒ `q` is at or above `p` | `subtract` reads the stored node at the same path; `above` holds only `below` leaves of nodes above (`TrieOps.kt:450-463`) |
| L2 | A cover from strictly above needs an any mark | `below` of `subtractSubsumed` reads only `it.any` (`Groups.kt:447-448`) |
| L3, L4 | A compaction goes down only, and only an any mark compacts | `Groups.kt:336-338` |
| L5 | The cover of an exact stored mark does not read the stored header | `it.exact` in both `at` branches (`:445`) |
| L6 | The cover of an exact target mark does not read the target header | the target header enters only `coversAny`, `atAny` (`:442-443`) |
| L7 | `packet` keeps the header while the root has an any mark | `admittedTree` (`:249-254`) |

Attack table (can a packet change an old atom off the focus?):

| Path | Answer |
| --- | --- |
| The compaction of another tree | No. It reads only the atoms of that tree, which are old; a removal makes covers smaller. |
| The cover of an old atom by a new atom of another tree | Only on the focus (L1, L2). A cascade only removes cover. |
| Protection, exclusion, marks | One lane holds one protection class (`packet` sets `nonSubsumable`, `:304-306`). `admits` only restricts `below`; the focus holds the whole subtree below an any atom. A header change to an existing header fires `mergeEqualHeaders`, and the focus becomes FULL (example E3). `TaintGroup` has no mark exclusion. |
| The fresh parts | A function of the stored list and `before` (`:287-292`). Equal lists give equal fresh parts (`call_eq` compares both). |
| A stored lane that is not a fixpoint | Breaks the equality: gap G1. |

### 3.4 Invariant F and gap G1

Writers of a stored lane (`trees` is private, `Groups.kt:259`):

| Writer | Keeps F? |
| --- | --- |
| Constructor (`ConclusionGroup` `:508`, `:519`; `ConjunctionStore.kt:133`; `DiagonalRelations.kt:139`) | Yes: the empty lane is a fixpoint (`empty_fixpoint`). |
| `addAll` (`:285-286`), `add` (`:270-273`) | Yes: the exit list of the loop is a fixpoint (`exit_fixpoint`, `call_fixpoint_full`, `call_fixpoint`). A merge without a change stores nothing (`:283`). A throw in `canonicalize` stores nothing (`list` is a copy). A throw in the fresh-part loop (`:287-292`) comes after the store of a fixpoint list (`:285-286`): F holds, and that call loses its fresh parts in both forms (older than Q2). |
| `restoreCurrent` (`:263-267`); only caller `DiagonalRelations.addAll` (`DiagonalRelations.kt:139-148`) | Not always. It writes a stored mark slice with no `canonicalize`. |

The slice that `restoreCurrent` writes comes from `DiagonalRelations`. Its `addAll` write-back stores a canonical
lane. Its `compact` (`:206-231`) only removes positions (argued, not in Lean). `addDiagonal` (`:91-112`) stores the raw
`delta.geometry` for a fresh mark. One STAR, RO or WO tree is a fixpoint. One RW `[any]` tree is a fixpoint only if no
leaf is below another leaf, and `DiagonalDelta` (`DiagonalDelta.kt:22-35`) does not check this.

Example E4 (Lean `e4_gap`): the slice `{x.f.[any]7, x.f.g.[any]7}` and the packet `x.h.[any]7`. CURRENT compacts
`x.f.g.[any]7` away. The focused form keeps it, because `x.f.g` is off the focus. The fresh parts are equal
(`{x.h.[any]7}`); the stored rows differ, and the written-back lane is still not a fixpoint. INFERENCE: the
producers (`toDiagonal`, `NeutralRelationBatch.kt:183-200`) give compact geometries; the shadow runs found 0
differences, also in run 1, where this path runs. Not proved.

Fix N5 (recommended, decision D-Q2a): `DiagonalRelations.kt:148` calls `addAll` with the FULL focus. It is exact by
construction, and CURRENT already runs the full form there, so the cost of this path does not change.

With N5, for every sequence of packets from the empty lane, both forms give the same lanes and fresh parts after
every call (`run_eq`), and one tree per slot (`call_nodup`).

### 3.5 Principal examples

Fields `f`, `g`, `h`, `k`; marks 7, 8, 9. "exact" is the header (`[any-taint]`, RW, `Empty`) of a tree without any
marks. Each row is a `decide` check in `FocusedTaintGroup.lean`; the last column counts the atoms that the first pass
tests (`tested`, `tested_le`).

| Case | Lane before | Packet | CURRENT (lane; fresh) | NEW | Atoms tested |
| --- | --- | --- | --- | --- | --- |
| E1 exact packet below an old `[any]` leaf | RW `[any]` `{x.f.[any]7, x.h.k.[any]8}` | exact `{x.f.g:7}` | lane unchanged: `x.f.[any]7` covers `x.f.g:7`; no fresh part | same | 3 / 2 |
| E2 `[any]` packet above old exact leaves | exact `{x.f.g:7, x.h:8}` | RW `[any]` `{x.f.[any]7}` | exact `{x.h:8}`, RW `[any]` `{x.f.[any]7}`; fresh: RW `[any]` `{x.f.[any]7}` | same (`x.f.g:7` is on the focus, `x.h:8` is off) | 3 / 2 |
| E3 rule step | exact `{x.h:9}`, RO `[any]` `{x.f.[any]7, x.g:8}` | RW `[any]` `{x.f.[any]7}` | the RO tree loses `x.f.[any]7`, becomes exact, `mergeEqualHeaders` fires: exact `{x.h:9, x.g:8}`, RW `[any]` `{x.f.[any]7}`; fresh: exact `{x.g:8}`, RW `[any]` `{x.f.[any]7}` | same; the second round is FULL | 4 / 2 |
| E4 lane not a fixpoint (G1) | RW `[any]` `{x.f.[any]7, x.f.g.[any]7}` (restored) | RW `[any]` `{x.h.[any]7}` | RW `[any]` `{x.f.[any]7, x.h.[any]7}`; fresh: RW `[any]` `{x.h.[any]7}` | without N5: `{x.f.[any]7, x.f.g.[any]7, x.h.[any]7}`; with N5: same as CURRENT | 3 / 1 |

### 3.6 Semantic scope and hidden changes

Changed: the number of trie nodes that `canonicalize` visits. Unchanged: everything that the analysis can see, on
every lane with F; the rule steps; `FlowGroup`; `subsumeTaintLane` (H1S, `Groups.kt:461-498`, its own cover code).

| Check | Result |
| --- | --- |
| Data-class equality and hashing | No new field in `TaintTree`, `TaintLeaves`, `TrieNode`. Stored trees are structurally equal (`Conclusions.kt:75-77`). |
| Memo keys | `SubtractKey` and the focused key live inside one call; the focus enters the key by identity; the result is a function of the key. |
| Node identity | Off the focus both forms return the input node. On the focus both keep the object where nothing goes. |
| Fresh parts | `minusNode` (`TrieOps.kt:342-349`) is structural; equal lists give equal fresh parts. |
| Interner | `packet` (`Groups.kt:304`, the only `internIfRequired` call on the `TaintGroup.addAll` path; the other callers, `FlowGroup.insert` `:34, :59` and `subsumeTaintLane` `:484`, do not change) runs at the same points in both forms. |
| Cancellation | Fewer checkpoints; a throw in `canonicalize` stores nothing in both forms; a throw in the fresh-part loop comes after the store in both forms (§3.4). |
| The prototype shadow check | It stored the CURRENT list and compared header and root only, so it checked single calls on CURRENT states. The test of §3.8 compares with `TaintTree.equals`. The s-on launch checks the trajectory of the focused form only at SARIF level. |

### 3.7 Cost

Where it runs: every `TaintGroup.addAll` that changes its lane (`ConclusionGroup.addAll`, `ConjunctionStore`, the
temporary group of `DiagonalRelations`, which stays FULL). CURRENT: O(passes × trees × lane nodes) per call. NEW:
O(passes × trees × focus nodes); the worst case (an any atom at the packet root, or a rule step) equals CURRENT.

| Measure (C = `sapp-landing-20261217`, `C/ki1/README.md` §4, §6.1) | Value |
| --- | --- |
| Stirling B6 lane `SettingsController#updateConnectionsSettings(Map)` | 6,129,259 calls; 2,693,481 change the lane; largest lane 25,210 nodes; 5.9 packet nodes per call |
| B6 lane time, prototype | 521.4 s (shadow, both forms) → 50.3 s (on) |
| B6 run time, prototype | 564.1 s (shadow) → 76.6 s (on); parent and landing 455-510 s (no census) |
| Stirling launch with the prototype (s-on) | RUN_LIMIT, 33 + 3 results, SARIF equal to the parent; one launch. The final launch without the prototype also completes and 4 landing launches stall, so the prototype does not explain the completion (`C/ki1/README.md` §2.6) |
| Conductor B4 | 279.5 s (landing) → 250.5 s (c-on, n = 1; the lane is 4-7 % of the samples). Launches without the prototype gave 256.9 s (final) and 296.7 s (c5): the difference is inside the spread |
| FULL widenings | 1,253 of 3,543,083 checks to the Stirling B6 barrier; 2,388 of 1,165,908 in the dataflow suite |

The `KI1_FOCUS` counters are cumulative per launch. The proposal's "0 differences in 6,247,281 checks" (7.4 M with
the suites) adds the per-run lines; the Stirling count to the B6 barrier is 3,543,083 (4.7 M with the suites), with 0
differences.

The prototype times were measured with census counters on. The landed form is not measured yet.

### 3.8 Tests

1. A test-only assertion in `TaintGroup.addAll`: after the focused `canonicalize`, compare the list with the FULL
   `canonicalize` of a copy, by `TaintTree.equals` and order (`org.opentaint.util.assert`, which runs only with
   JVM assertions on; `core/opentaint-utils/common-util/.../Assertions.kt:7-17`). Gradle test tasks run with
   assertions on. No launch script in the repository passes `-ea` (INFERENCE that production does not; decision
   D-Q2b). The assertion roughly doubles the lane time in tests.
2. The dataflow suite (run the task of the included build `opentaint-dataflow-core`) and the jvm suite. The shadow
   prototype made 1,165,908 checks there with 0 differences.
3. New unit tests E1-E3 (`TaintGroup` level) and a G1 test (`DiagonalRelations`: `addDiagonal` with RW `[any]`
   `{f, f.g}` for a fresh mark, then `addAll` of `x.h.[any]`; expected rows `{f, h}`).
4. The gate (§6).

### 3.9 Not proved

- The atom form of the trie walk and the transcription of the Kotlin rules (`K`): read from the code.
- That `DiagonalRelations.compact` keeps a slice a fixpoint: argued. N5 removes the need for the `addDiagonal` case.
- Termination of `canonicalize` is a hypothesis (older than Q2). Concurrency is not modeled (one writer per group).
- `tested` counts atoms, not trie nodes or memo lookups.
- A compaction that empties a tree throws in Kotlin (`Groups.kt:340`); the model keeps an empty tree. Both forms do
  the same.
- The s-on and s-shadow launches had different widening counts at run 4 (331 against 337, cumulative). INFERENCE:
  the order of arrivals between launches, not a difference of the forms.

## 4. Q4: the same focus for `FlowGroup.addAll`

This part gives `FlowGroup.addAll` a focus, as Q2 does for `TaintGroup`. It is designed and proved; it is not built
and not measured. After each call the stored list and the returned new parts are the same as CURRENT (the P3 form,
`ap/Groups.kt:68-82`), on every stored list with invariant F. Two claims of the proposal hold only in a corrected
form, and the Q2 helper cannot be reused unchanged (§4.3).

Lean: `spec/lean/ApSpec/FocusedFlowGroup.lean` (63 theorems; it reuses `ApSpec.FlowGroupIncremental` and
`ApSpec.FlowGroupIncrementalImpl`, the P3 model).

### 4.1 Terms of this part

| Term | Meaning |
| --- | --- |
| row | One `FlowTree` of a `FlowGroup` list (`ap/Conclusions.kt:27-50`): a header and a FLOW trie. A FLOW leaf is `LEAF` or `NONE` (`Trie.kt:13-17`), so a row is a set of positions (field paths). |
| header | (tail, kind, mark exclusion, field exclusion `E`). One list holds at most one row per header (rule U, `insert`, `Groups.kt:25-37`). |
| `S` | The stored list that a call reads (`before`, `Groups.kt:70`). |
| NEW position | A position of a row that the row of `S` with the same header does not have. NEW is by header: a leaf that moves to another header is NEW under the new header. |
| widening header | An `rw` `[any]` header or an `[any-taint]` header. Only their leaves cover or compact positions below them (C1, C2 of the any-kinds rules). |
| `fresh`, `wide` | Two call-local tries. `fresh` holds every NEW position of the call; `wide` holds the NEW positions of rows with a widening header. |
| visible position | A position in `fresh`, or strictly below a position of `wide`. |
| `kindJoin` pair, common leaf | Two rows `i ≠ j`, both `[any]`, not both `rw` (`Groups.kt:153-157`); a position that both rows have (`:158-159`). |
| F | Invariant F of the stored list: F1 a pass changes nothing; F2 `mergeMustOverlap`, `kindJoin` and the promotion find nothing; F3 rule U. |

Example rows use the fields f, g, h, k and the marks markA, markB, markC. `[ro-any]∖{markA}: f.g, h` is a row with the
header `[ro-any]`, the mark exclusion `{markA}` and the positions `f.g` and `h`.

### 4.2 CURRENT (`ap/Groups.kt`)

| Part | Lines | Behavior |
| --- | --- | --- |
| `insert(t)` | 20-62 | T1: a row with the same header: `subtractSubsumed(pending, list)`, `mergeAddDelta`, return the delta. T2: a row with the same tail, the same root and the same mark exclusion or the same `E` (`:39-43`): if the merged header equals the stored header, return null (`:51-52`); else remove the row, the pending header gets the intersection of the exclusions and the join of the kinds, continue. Else: `subtractSubsumed`, append. The return value is exactly the positions that the list got, under the final header. |
| `addAll(t)` | 68-82 | `before = copy`; `insert(t)` (its return value is not used); P3 early return if the rows did not change; `canonicalize(list, before)`; `newPart` of each row; a throw restores `before`. |
| `canonicalize` | 91-108 | Loop: rows that are not objects of `cleanRows` are dirty. A clean row: `subtractSubsumed(row, dirty)`; a dirty row: `subtractSubsumed(compactPacket(row), list − row)`. Then `mergeMustOverlap`, else `kindJoin` + `insert(joined)`, else `insert(promotion)` or stop. |
| `compactPacket` | 197-216 | Only an `rw` `[any]` or an `[any-taint]` row. It walks every leaf position of the row. |
| `subtractSubsumed` | 218-241 | For each other row, one walk of the whole target trie. |
| `kindJoin` | 152-174 | For each ordered pair: `diff = minusNode(a, b)`, `common = minusNode(a, diff)`: two walks of the whole of `a`. The first pair with a common leaf: both rows lose it, the caller inserts the joined row (`[any]`, E = ∅, the intersection of the mark exclusions, the join of the kinds). |
| Writers of the list | 34, 53, 59, 79, 99, 165-169, 189-190 | `insert`, `addAll` (restore), `canonicalize`, `kindJoin`, `mergeMustOverlap`. No other writer. |

The comment of F at `Groups.kt:7-13` does not name `kindJoin`. It is CURRENT behavior: the loop exits only after
`kindJoin` returned null on the same list (`:104-106`); the P3 early return keeps `S`; a throw restores `S`
(Lean: `kjFree_of_stored`). Q4 depends on it, so the comment must say it.

### 4.3 The claims of the proposal

| Claim | Result | Lean |
| --- | --- | --- |
| (a) "Under F, a clean pair has no common leaf" | HOLDS when "clean" means a row object of the stored list `S`. REFUTED for the P3 `cleanRows`: after a pass every row is clean in that sense, and two such rows can share a leaf (E2). | `claimA_stored_pair`; `claimA_p3_clean_refuted` |
| (b) "`kindJoin` needs only the pairs with a dirty row and only the new part of that row" | HOLDS in this form: a common leaf is NEW in one row of the pair, so `common(a, b) = (NEW(a) ∩ b) ∪ (a ∩ NEW(b))`, inside `fresh`. REFUTED: NEW of both rows (E2: the `ro` row has no NEW leaf and still joins); NEW of the last loop iteration only (E4: the second join); NEW by position, not by header (E5). | `kj_sound`, `commonFoc_eq`, `kjFind_foc_eq`; `claimB_both_new_refuted`, `claimB_last_iteration_refuted`, `header_change_is_new` |
| (c) "The compaction and the subsumption need only the focus of the new part" | HOLDS with two corrections: (c1) the focus also widens below a NEW `[any-taint]` leaf (E6), and not below an `ro` or `wo` leaf; (c2) the new part is that of the whole call: the MUST merge, `kindJoin` and the promotion add NEW positions in later iterations (E4). | `vis_sound`, `passFoc_eq`, `passFoc_superset`; `focus_must_widen_cover`, `focus_must_widen_compact`, `claimC_anyTaint_widens` |
| "Reuse `subtractFocused` of Q2" | The walk fits; the widening test does not. Q2 widens below a leaf with an any mark (proto `TrieOps.kt:511`); a FLOW leaf never has one (`FlowLeaf.hasAny = false`, `Trie.kt:16`). Unchanged reuse gives wrong lists in E1, E3, E5, E6. Q4 widens from the header of the delta (`wide`). | E1, E3, E5, E6 |

### 4.4 NEW

```text
class Focus:                                      // NEW, one per addAll call; never stored
  fresh: FlowNode? = null                         // ⊇ every NEW position of the call
  wide:  FlowNode? = null                         // ⊇ the NEW positions of rows with a widening header
  add(d):                                         // d = a non-null return value of insert
    fresh = fresh ∪ d.root
    if widens(d.header): wide = wide ∪ d.root
widens(h) = (h.tail == ANY && h.kind == RW) || h.tail == ANY_TAINT

addAll(t):
  before = copy(list); focus = Focus()            // NEW: focus
  try:
    insert(t)?.let(focus::add)                    // NEW: keep the return value
    if sameRows(list, before): return []          // CURRENT (P3)
    canonicalize(list, before, focus)
    return [newPart(r, before) for r in list]     // CURRENT
  on throw: list = before; rethrow                // CURRENT

canonicalize(list, clean, focus):
  cleanRows = clean
  loop:
    dirty = rows of list that are not objects of cleanRows                        // CURRENT
    list = [ r in cleanRows ? subtractSubsumed(r, dirty, focus)                   // NEW: focus
                            : subtractSubsumed(compactFocused(r, focus), list − r, focus)
             for r in list ]
    cleanRows = list
    if mergeMustOverlap(list, focus): continue    // NEW: its insert result goes to focus.add
    j = kindJoin(list, clean, focus)              // NEW: focused; clean = before (the stored list S), not cleanRows
    if j != null: insert(j)?.let(focus::add); continue
    p = promotion(list) ?: break                  // CURRENT
    insert(p)?.let(focus::add)                    // NEW: keep the return value

kindJoin(list, before, focus):
  f = focus.fresh ?: return null                  // NEW: no NEW position, no common leaf
  for i, for j with the CURRENT order and guards:
    if a and b are objects of before: continue    // NEW: claim (a)
    common = intersectOn(a.root, b.root, f) ?: continue      // NEW: replaces the two minusNode walks
    ... CURRENT lines 160-171 ...
  return null
```

| Row | Label | Change |
| --- | --- | --- |
| F1 | NEW | `subtractFocused` with a cursor: FULL, or (`freshNode`, `wideNode`). A child of a cursor is FULL when `wideNode` has a leaf; it is null (off the focus: return the node unchanged) when `freshNode` has no such child. It generalizes the Q2 helper; Q2 keeps its own widening test (an any mark). |
| F2 | NEW | `compactFocused` replaces `compactPacket` in `canonicalize`: `subtractFocused(r.root, r.root, cursor(focus), at = NONE, below = it, admits = r.exclusion)` for a widening header. |
| F3 | NEW | `intersectOn(a, b, f)`: the positions of `f` that are leaves of `a` and of `b`; one walk of `f`, `a`, `b` together. |
| F4 | CURRENT | `insert`, `mergeMustOverlap` (except that its `insert` result goes to the focus), `promotion`, `newPart`, `sameRows`, `ConclusionGroup`, `TaintGroup`. `insert` and `promotion` keep the FULL walk. |
| F5 | NEW, optional | NP: read the new parts on `fresh` only (`deltaFoc_eq`). I1: in T1 of `insert`, remove the positions of the row with the pending header before the cover scan (`insertFirst_eq`). Both are proved exact; each needs a decision (D-Q4a). |

Q2 widens to FULL after a rule step; Q4 adds the delta of the rule step to the focus. Both are exact. INFERENCE:
`kindJoin` has 13.4 % of B10. This share is the cost of its two `minusNode` walks per pair in each loop iteration,
with or without a join, so it does not count rule steps. If many calls make a rule step, a FULL widening would lose
most of the gain; the census of D-Q4b counts the `kindJoin` steps.

### 4.5 Proof (Lean names)

| Lemma | Statement | Lean |
| --- | --- | --- |
| Focus soundness | Under F, U and the call invariant (every NEW position is in `fresh`, every NEW position of a widening row is in `wide`): a position that is not visible is not compacted and no other row covers it | `vis_sound` |
| Focused pass | The pass over the visible positions equals the P3 pass; a walk over a superset is equal too | `passFoc_eq`, `passFoc_superset`, `passRowFoc_eq` |
| Claims (a), (b) | Stored pairs share no leaf; a common leaf is NEW in one row of the pair; the focused `kindJoin` finds the same first pair and the same common part | `claimA_stored_pair`, `kj_sound`, `commonFoc_eq`, `kjFind_foc_eq` |
| Focused loop | The focused loop gives the P3 list; the call invariant holds at each step | `loopFoc_eq`, `inv_step`, `Laws.ins_step`, `Laws.mrg_step` |
| One call | On every stored list with F the focused call gives the P3 call and the native call (list and new parts) | `callFoc_eq`, `callFoc_native` |
| F is kept | When its loop exits (`exits`), the focused call stores a list with F; the empty list has F; a sequence of calls from F, each with a loop exit (`AllExit`), gives the native results | `callFoc_stored`, `stored_empty`, `runFoc_eq` |
| Concrete relations | The `covAt` and `dom` of `Groups.kt` cover only at or below a leaf, and below only for a widening header | `Concrete.covLaw`, `Concrete.domLaw`, `Concrete.covRefl` |

Parameters with laws: `insD` (the production `insert` with its return value), `mrgD` (`mergeMustOverlap` with the
deltas of its `insert`), `promote`. Law: each step keeps U and moves a position only to its header in the old list or
into a returned delta with its header (code argument: T1 adds the delta to the row with its header, T2 only removes,
the fresh branch appends the returned tree; `mergeMustOverlap` shrinks two rows, then inserts). `kindJoin` is modeled
exactly (`kjAt`, `kjFind`, `shrinkAt`, `kjStep`).

### 4.6 Principal examples

All rows are `decide` checks in `ApSpec.FocusedFlowGroup.Concrete`.

| # | Stored list `S`; packet | CURRENT | NEW (focus) | Refuted shortcut |
| --- | --- | --- | --- | --- |
| E1 | `[ro-any]∖{markA}: f.g, h`; `[rw-any]: k`. Packet `[rw-any]: f` | T1 adds `f`; `f` covers `f.g` of the `ro` row. List: `[ro-any]∖{markA}: h`; `[rw-any]: k, f` | `fresh = wide = {f}`; the walk visits `f` and below in both rows; `h`, `k` not visited; same list | no widening below `f`: `f.g` stays |
| E2 | `[ro-any]: f`; `[wo-any]: g`. Packet `[wo-any]: f` | T1 adds `f` to the `wo` row; `kindJoin` on `f`: the `ro` row goes, `wo` keeps `g`, `[rw-any]: f` is appended | `fresh = {f}`; the pair (stored `ro`, changed `wo`) is walked on `fresh`; same | (a) with P3 clean rows; (b) NEW ∩ NEW = ∅ |
| E3 | `[rw-any]: f.g`. Packet `[rw-any]: f` | T1 adds `f`; the compaction removes `f.g` | `fresh = wide = {f}`; same | no widening: `f.g` stays |
| E4 | `[ro-any]∖{markA}: h`; `[wo-any]∖{markA}: f`; `[wo-any]∖{markB}: g`. Packet `[ro-any]∖{markA}: f, g` | two joins: `[rw-any]∖{markA}: f`, then `[rw-any]: g` | `fresh = {f, g}`, then `+{f}`, `+{g}`; both joins found | a focus with only the last delta misses the join on `g` |
| E5 | `[rw-any]∖{markA}: f`; `[rw-any]∖{markB}: f`; `[ro-any]∖{markC}: f.g`. Packet `[rw-any]∖{markC}: f` | T2 twice; the row `[rw-any]: f` covers `f.g` of the `ro` row | `insert` returns `[rw-any]: f`; `fresh = wide = {f}`; same | a focus by position is empty: `f.g` stays |
| E6 | `[any-taint]: f.g`. Packet `[any-taint]: f` | the compaction removes `f.g` | `[any-taint]` widens: `wide = {f}`; same | widening only below `[any]`: `f.g` stays |

### 4.7 Semantic scope and hidden changes

Changed: the work of one `FlowGroup.addAll` call. Unchanged: the stored rows and their order, the returned new parts
and their order (`callFoc_eq`, `runFoc_eq`), field transfer, kinds, the MUST merge, the promotion, the hand-off.

| Check | Result |
| --- | --- |
| Data-class equality and hashing | No stored class changes; `Focus` and the cursor are call-local. `FlowTree` equality stays structural (`Conclusions.kt:45-49`). |
| Row objects (P3 `cleanRows`) | A focused walk returns the input node where it removes nothing, so `subtractSubsumed` and `compactFocused` return the same row object, and the same rows are clean in each iteration. Code argument (the model has no object identity). |
| The joined row | CURRENT can pass `a.root` itself as `common` (`:159`); Q4 passes an equal new trie. Equal after `insert`; only node sharing differs. |
| Interner | Only `insert` interns; Q4 makes the same `insert` calls in the same order. |
| Cancellation | Fewer checkpoints; a throw restores `before` (P3). |

### 4.8 Cost

Where it runs: every `FlowGroup.addAll` call. 99 % of the B8/B10 calls come from `BlockRunState.emitAfter →
emitCovered → … → ScopedEdgeStore.addAll → ConclusionGroup.addAll` (`C/analysis/perf/hotspots.md` §A4).

| Part (Stirling final launch) | B8 (47.7 s; parent 34.1 s) | B10 (92.2 s; parent 64.9 s) | Q4 acts on it |
| --- | --- | --- | --- |
| `FlowGroup.addAll` | 56.3 % | 60.6-62.6 % | — |
| `canonicalize` (with `kindJoin` 13-15 %, `subtractSubsumed` 16.6 % in B10) | 33.2 % | 30.8-31.8 % | yes |
| `insert` | 18.8 % | 24.4-25.1 % | no (I1: a part) |
| `newPart` | — | 4.5-4.7 % | no (NP: yes) |

INFERENCE (the share times the run time, if Q4 removed its part completely): B10 at least about 63 s, B8 at least
about 32 s. That is about the parent time. The proposal estimate "B10 40-60 s" needs most of the `insert` share too.
With NP: B10 at least about 59 s. Q4 alone cannot reach 40 s. Not measured: rows per list, nodes per row, `fresh`
nodes per call, loop iterations per call, the share of calls with a `kindJoin` step. A census on a proto
branch comes before the build (decision D-Q4b).

MEASURED (census of the design round, same calls; the design document §4.2): 1.86 rows and 700 row paths per call,
7.1 `fresh` positions per call, `kindJoin` steps rare (B10: 1,174); `canonicalize` B8 12.1 → 3.8 s, B10 20.5 → 6.4 s
(v2 walk); NP `newPart` 2.78 → 1.86 µs per call; I1 no gain (1.69 → 1.66 µs per `addAll` call). The bound above
holds: B10 off 89.7 s, minus about 17 s with Q4 + NP.

### 4.9 Tests

1. A test-only reference: copy the CURRENT `FlowGroup` (with kinds and `kindJoin`) to the test sources as
   `CurrentFlowGroupReference` (as `NativeFlowGroupReference.kt`, which has no `kindJoin`). Random sequences as in
   `FlowGroupIncrementalTest`, with `ro`/`wo`/`rw` kinds, mark exclusions, `[any-taint]` rows, both layers. After
   each call: equal new parts and rows (values and order), and F with `kindJoin`. Coverage asserts: `kindJoin` steps,
   T2 header changes, widening cases and calls with two or more iterations are each > 0. Unit tests E1-E6 by name.
   Test bodies have the type `Unit`.
2. A shadow run on a proto branch only (both forms on copies; Stirling runs 1-11 and the suites; expected 0
   differences). Not in the landed code.
3. The existing tests stay: `FlowGroupIncrementalTest`, `AnyKindStoreTest`, `AnyKindOrderTest`, `AnyKindOracleTest`,
   `GroupMergeTest`, `Run1FieldPreservationTest`.
4. The gate (§6).

### 4.10 Not proved

- The trie walks against the pointwise model: `subtractFocused` and `intersectOn` are modeled as "the CURRENT
  computation on the visited positions, the input node elsewhere" (a code argument, as for P3).
- The laws of `insert` and `mergeMustOverlap`; object identity of rows and nodes: code arguments.
- `compactFocused` with a FULL cursor equals `compactPacket`: code argument, not in Lean. `compactPacket` is a
  per-leaf prefix walk (`Groups.kt:197-216`), not `subtract`. They agree because an `[any]` FLOW row has `E = Empty`
  (`Conclusions.kt:41`), so `admits = r.exclusion` admits every field, and for `[any-taint]` both read `E` only at
  the first step below a covering leaf (`Groups.kt:205`; `TrieOps.kt:427, 450-456`).
- The loop fuel: the model has fuel, as P3; `callFoc_stored` needs the loop exit and `runFoc_eq` needs it for every
  call. Production termination is argued in the comments at `Groups.kt:101-102` and `:149-151` (not proved).
- The gain (§4.8).

## 5. Lean

| Module | Part | Theorems | Main results |
| --- | --- | --- | --- |
| `ApSpec/LoopRepeatSignature.lean` | Q1 | 152 (32 audited by `#print axioms`) | `gate_sound`, `restrict_gateOK`, `T_CUR`, `S1_gate_complete`, `backClosed_S1`, `S1_coarsen`, `T_V2`, `T_V2_coarser`; VECTORs CEX-1 to CEX-5; KI1 shapes `ki1*` |
| `ApSpec/FocusedTaintGroup.lean` | Q2 | 53 (19 examples) | `inv_merge`, `inv_shrink`, `pass_eq`, `canon_eq`, `canon_widen`, `call_eq`, `call_fixpoint`, `run_eq`, `laws_K`, `tested_le`; `e4_gap` |
| `ApSpec/FocusedFlowGroup.lean` | Q4 | 63 | `vis_sound`, `passFoc_eq`, `kj_sound`, `kjFind_foc_eq`, `loopFoc_eq`, `callFoc_eq`, `callFoc_native`, `callFoc_stored`, `runFoc_eq`; refutations of the uncorrected claims |

Check (18 Dec, on this tree): `cd spec/lean && lake build` builds all 231 jobs; `lake env lean audit.lean` audits
53,692 ApSpec declarations, 0 with an axiom other than `propext` and `Quot.sound`. No `sorry`, `axiom`,
`Classical`, `noncomputable` or `native_decide` in the three modules. The three modules are imported in
`ApSpec.lean`. `FocusedFlowGroup` imports the P3 modules `FlowGroupIncremental` and `FlowGroupIncrementalImpl`; the
two other modules are self-contained.

What the models do not check: Lean does not read the Kotlin code. The atom form of the trie walks (Q2, Q4), the
laws of `insert` and `mergeMustOverlap` (Q4), the transcription of the cover rules (`laws_K`, `Concrete.covLaw`) and
the correspondence of the Q1 model to the engine (A1-A13) are code arguments.

## 6. Tests and gate

Q2 and Q4 each land alone, Q2 first. For each:

1. The suites: the dataflow and jvm modules (the dataflow task of the included build `opentaint-dataflow-core`;
   a bare `gradlew test` skips it), the root analysis tests (the 18 known failures only), the rule suite in
   bidirectional mode, Lean (`lake build`, `audit.lean`).
2. The test-only equality checks of §3.8 and §4.9, with JVM assertions on.
3. The gate of the proposal: the confirmed and provisional results equal to `e0d20fe02` on OWASP, Conductor,
   Stirling-PDF and the acyclic baselines (Stirling-PDF: 36 when the launch ends at the run limit; the acyclic
   baselines must also converge as with `e0d20fe02`); paired launches against `e0d20fe02` under
   one machine state; Stirling-PDF at least 3 launches per build (KI1 depends on the arrival order). A changed
   result stops the landing and goes to the user.
4. No flag, switch or counter in the landed code. The shadow forms stay on proto branches.

## 7. Decisions for the user

| # | Question | Options | Recommendation |
| --- | --- | --- | --- |
| D-Q1 | Q1 | (a) select no Q1 rule; KI1 stays open; (b) close the open point of §2.9 first: a start-level model and a proto census (kept N words of jAnyReal, jBaseReal, Stirling F5/F7: exits of the extra start, AL image tails, `ExtObs(x, N) = ExtObs(x, D)`); (c) open a design round on the F5 order split (the lane premises of §2.9) | (a), with (b) only if you want the last open point closed. INFERENCE: (b) most likely confirms (a) for jBaseReal; for jAnyReal (STAR AL images) and Stirling-PDF it is the only way to know |
| D-Q2a | Gap G1 of Q2 | (a) FULL focus when `DiagonalRelations.kt:148` calls `addAll` (N5); (b) prove that `addDiagonal` geometries are compact and assert it in tests; (c) reject such geometries at `addDiagonal` (a semantic change outside Q2) | (a): exact by construction, no cost change on that path |
| D-Q2b | The Q2 equality check | (a) a test-only `org.opentaint.util.assert` in `TaintGroup.addAll` (JVM assertions only); (b) a separate test hook | (a); check once that production launches do not pass `-ea`. The assertion roughly doubles the lane time in tests |
| D-Q4a | Optional parts of Q4 | NP (new parts on the focus), I1 (`insert` T1 subtracts its own row first); both proved exact | decide after the census of D-Q4b; I1 is the only part that acts on the `insert` share (25 % of B10); it acts on its `subtractSubsumed` part (13.7-13.9 % of B10) |
| D-Q4b | Q4 census | a proto census (rows, row nodes, `fresh` and `wide` nodes, loop iterations per call, `kindJoin` steps per call) on Stirling B8/B10 before the build | yes: the expected gain is not measured, and its upper bound is about the parent time |
| D-Q24 | One focused walk for both groups | (a) one `subtractFocused` with a cursor (FULL, or fresh and wide nodes); Q2 keeps its widening at an any mark; (b) two helpers | (a) |

## 8. Not proved, not measured

- Q1: the engine start layer, record sharing, calls, nested loops, the backward direction and several runs are
  outside the model (§2.6). The review rows R-F1 to R-F9 are code reads; the backward case of R-F3 needs one
  inferred row. The KI1 triple of §2.2 is reconstructed, not logged. The census of D-Q1 (b) is not run.
- Q2: the prototype times are with census counters on; the landed form is not measured. G1: no proof that
  `addDiagonal` geometries are compact (N5 removes the need). `DiagonalRelations.compact` keeping a slice a
  fixpoint is argued. Termination of `canonicalize` is a hypothesis.
- Q4: not built, not measured. The gain bounds of §4.8 are INFERENCE. Object identity of rows and nodes is argued,
  not modeled.
- All parts: concurrency (one writer per group) is not modeled.
