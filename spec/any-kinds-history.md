# `[any]` kinds: history

Companion of `spec/any-kinds.md`. The spec holds the current rules and the open questions. This file holds the
background: where the work came from, the requests and decisions of each review round, the rejected and superseded
options, the prototype defects, the review of the VERIFIED part, the id map of round 5, and (§10) the spec text that
rounds 27 and 28 moved out. Ids refer to the spec of the round named in each entry; the current ids are in the spec.

## 1. Origin

* Earlier record: `spec/next-iteration-l1-f1-o1.md` §2.12 and `docs/design/next-iteration-ro-any-20261202.md` (the
  prototype `proto/ro-any-20261201`, step 1). The user requests of rounds 1-5 are in the git history of
  `spec/any-kinds.md`.
* User requirement R0 (2 Dec 2026), also in the spec: "The rule can't slow down anything -- it just replace [any] with
  something more special. No new propagations or edges or demand."
* Rounds 1-20: 1-3 Dec 2026. Round 21 (3 Dec, user: "compact and condense the spec"): this file was split off the spec.

## 2. Decisions with their rounds and user words

The DECIDED table of the spec before round 21, as it was:

| # | Decision | Consequence in this spec |
| --- | --- | --- |
| U-K1 | (a) conservative join + re-delivery; round 8 (user): re-delivery on every change, and a cover joins the lifted kind | lattice `ro, wo < rw`; at most one kind change per row; re-delivery on `ro → rw` and `wo → rw` (K.4, DV1); the cover lift (§6 LF1-LF9, ST6-ST11, LJ1-LJ10) |
| U-K4 | keep `wo` in the implementation | computed, carried, reversed (§8.2); read as a pair kind by ES3 (§4.3, round 16) |
| U-K10 | (b) keep CURRENT: a widening keeps the D STAR fact (user, round 5) | a read below a D STAR fact is `rw` in run 1 (TR3a', BR7a); later runs: U-K11 |
| U-K11 | (b) (user, 2 Dec): a read below a D STAR fact is `ro` in later runs; the TAINT array-element cleaner takes the FLOW rule | TR3, BR7, CA14, CL10; DV5; `taint_clean_kept_ro` |
| U-K12 | (a) fix only CL10 (user, 2 Dec); the other TAINT cleaner rows that differ from FLOW are known issues KI1, KI2 (§12.1) | no decision depends on them: they give `[any]` or `[any-taint]` D facts, not D STAR facts (U-K11 holds), and the key rule reads only FLOW rows |
| U-K13 | (a) (user, 2 Dec): the key rule fires only for an N must added fact | K7: a D must added fact keeps the D reply `r.[rw-any](markT)` D; its must-start result `r.[any-taint](markT)/∅` D is CURRENT (MD1-MD7 give the D must facts) |
| U-K18 | (a) (user, 3 Dec, round 13): a TAINT `[ro-any]` entry gives only the `$` start at or above the entry, and none below; a must added fact gets `x.p.$(markT)` | §4.2 ES2a-ES2g; ES2d DECIDED; the must result comes from the FLOW pair (§4.2.1, PO-E2-8); PO-E2-1..8 before it lands; the C2 index conflict: U-K19 |
| U-K20 | (a) (user, 3 Dec, round 16): no `$` companion below a `[wo-any]` entry; "we still need `$` companion for the rw" | §4.3 ES3a-ES3c DECIDED; ES3e keeps the companion at `[rw-any]`; EM1 (§4): the starts grow with the entry kind; gate before it lands (E3D3) |
| U-K21 | (user, 3 Dec, round 17): apply VG1-VG3, VG7-VG11, VG15; drop the Notation row of VG4 and drop K.5 (VG5, VG6); VG12 withdrawn; VG13, VG14: proposals with examples | §12.2 column "Round 17"; K.4 entry kind (VK1-VK4); §2.1 `exact_into` (CA15-CA18, U-K22); §8.2 holds the K.5 content; PD7 the NK1 list |
| Q-E1 | (b) (user, 3 Dec, round 18): C2 as now; the MUST added fact keeps the must start at `[wo-any]` and `[rw-any]` entries | §4 FLOW matrix and position table: no Q-E1 cell; the Q-E1 table is a record; ES1d, ES1e without Q-E1 notes; the losses Q1, Q5 stay (§8.4) |
| U-K5 | (b) (user, 3 Dec, round 18): no slot `[ro-any]/excl` now | TR7, BR6, CL3 stay `rw` after a write or a cleaner below; TR7 label |
| U-K9' | (a) (user, 3 Dec, round 18): accept DV-N, the produce form as specified | §8.5 DV-N; report changes are allowed where the produced fact is sound (`key_produce_sound`); B9 is measured before it lands; U-K9' (b) (`stepCovered` kinds) is rejected; routes: U-RO1 (open) |
| U-K8 | consequence of Q-E1 (b) (round 18, not a separate user answer): option (a) "Q-E1 removes Q1" is void, so only (b) remains: Q1 and Q5 stay as CURRENT | K2 (Q1), CA2 (Q5), §8.4 |
| U-K15 | (user, 3 Dec, round 20): NZ1 keeps the kind ("the analyzed code simply prepend a bunch of fields before the x object"); "turn wo into rw at the caller side, if we lose the exclusion" | §5.1 NZ1 `wo` kept (NZE4); LX; §2.1 `callKind` case for `a.$/E` of a FLOW `$` start, CA15, CA16 (`wo`), CA19 (`rw`); the cut rule is open (U-K23) |
| round 2 (1) | no requirement `req` | premise-instance meaning (K.1); loss Q1, Q5 (§8.4) |
| round 2 (2) | kinds by the `*` promotion policy, no kind by place | the maximal sound kind at every creation site; F and B rows in every table |
| R3-1, R3-3 | code samples with facts before and after | every table of §1-§3 |
| round 6 | one statement per example row (user, 2 Dec): earlier statements become facts before; callees are rows | §K, §1-§4, §9, §12.1 |
| R3-4 | avoid `rw` where a kind is sound; no new flags | the maximal sound kind; the key rule in the produce form (§2.3); the round-2 `twinCovered` bit is withdrawn |
| R3-5 | no new entity for the MUST added fact in the initial emission | §4 shows C2 as now, except at an `[ro-any]` entry, where the must added fact gets the `$` start of a STAR entry (ES2d DECIDED, ES1d PROPOSED): not a new entity; §2.3 reads only the added fact and the row; §8.3 is the analysis |
| round 5 | structure: statements, calls, rules, emission, intersection, storage, hand-off | §1-§7; id map §13 |
| round 8 (1) | a demand entry has a kind (user, 2 Dec: "it is not [any] but [any-ro]") | §4 and §5 kind columns (no cell changes); §7.3: the pair kind, its construction (HN1-HN6, DC1-DC14) and dedup (PD1-PD7); K.5 NK1 CHANGED (round 17: K.5 dropped; PD7, §8.2) |
| round 8 (2) | the summary edge normalization is a part of the spec (user) | §5.1 NZ1-NZ6; NZ1 changes a kind (U-K15); NZ4 makes a FLOW D STAR row (U-K16) |
| round 11 | the spec is VERIFIED up to §4 (user, 3 Dec): Notation, Kinds and §1-§3 do not change | a later rule names its conflicts with them (ESD2) |
| round 8 (3) | ST5 re-delivers as ST2; `[ro-any]` does not cover `ret.f` with its own kind (user) | ST5, ST6-ST11 (§6); the lift `wo → wo`, `ro → rw`, `rw → rw` (`liftBelow_sound`, `liftBelow_ro_vector`, `cover_join_sound`) |

The open questions before round 21 (the spec now gives each one a motivating example, §10.2). U-K17 option (c)
("concrete marks after B23") was dropped in round 21: a concrete-mark `[ro-any]` entry has its own decided rule, ES2.

| # | Question | Options (first = recommended) | Preferred by the examples (round 17) |
| --- | --- | --- | --- |
| U-K3 | Normalization (U-RO2) | (a) N0 (theorem only); (b) N2 (user text; fails R0: N2a-N2e) | (a): RV1, RV2 (an N must record saved by R1, read through its `wo` view), K12 |
| U-K6 | Overlap with SA/HZ/H1S/D2 (§8.8) | (a) keep all, no change; (b) other | — (no example in §1-§4: hand-off and SA rules, §8.8) |
| U-K7 | The identity of an `[any]` premise start (S1) is `ro` and `wo` | (a) store `ro` (no reader of `wo` there); (b) a fourth kind `id` below `ro` and `wo` | (a): S1 (§4), S3 (§3.1): the identity is stored as `[ro-any]` |
| U-RO1 | Route criterion for DV-N | (a) every reached sink stays reached (reports equal or a sound precision gain under U-K9' (a)); (b) all CURRENT routes stay | — (no example in §1-§4) |
| U-RO4 | O1 fixture is wo/rw-fed (E9) | (a) keep it as the O1 case and add a reduction of E5; (b) replace it | — (no example in §1-§4) |
| U-K14 | Does the pair kind refine the kind of a restricted row (P-K5, §5)? | (a) no: keep the row kind; the pair kind is a payload with no reader (as `wo`, U-K4); (b) adopt P-K5 under R1-R4 after a proto-branch check of A2 (B19); RF1 is a vector where A2 fails | (a): K9 (the restriction keeps the row kind, `restrict_ro_kept`); NZE5 (P-K5 would read a false `wo`) |
| U-K16 | NZ4 (§5.1): CURRENT makes a FLOW `$` D result of the restriction `*/∅` D, a widening, in a restricted run | DECIDED direction (user, round 10): fix NZ, keep the statement rules (TR3c, BR7c `ro`); the fix must meet NZ-R1. Open: the NZ4 shape (§5.1); round-8 options (a) `rw` reads and (c) keep the widening are withdrawn | keep the FLOW `$` D conclusion after a restriction (no `$` → `*`), as NZE8 does for TAINT: TR3c, BR7c, NZE6a; NZ4 meets no identity `$` (NZ1 runs first, §5.1); INFERENCE |
| U-K17 | ES1 (§4.1): a `$` start at a FLOW `[ro-any]` entry, as at a STAR entry | (a) adopt ES1a-ES1g: the C2 index keeps `entryKind` (PD5, ESD2); accept ES-S5 as at a STAR entry; a gate before it lands (ESD3); (b) as (a), but below the entry keep the CURRENT starts (ES1f CURRENT); (c) as (a), and concrete marks after B23; (d) do not adopt | (d): ESE5 (ES1 loses `a.h → r.g`; INFERENCE, B23); ESE1, ESE2 give the same rows. (a) if B23 shows that ESE5 does not occur |
| U-K19 | The C2 entry index has no kind today (PD5); ES2 (U-K18 (a)), ES3 (U-K20 (a)) and ES1 need `entryKind` = ⊔ of the pair kinds of an entry pattern (ESD2, PO-E2-7). Round 17: K.5 NK1 is dropped, so no VERIFIED text conflicts | (a) the C2 entry index keeps `entryKind` as a payload outside the key (as PD1); the other patterns keep no kind (PD7). VERIFIED (round 17, K.4): the store of a run is frozen before the run starts, so `entryKind` does not change during it and C2 needs no re-emission; (b) other | (a): ES2a-ES2f, ES3a-ES3c, ES3E3, ESE4 and VK1-VK4 read `entryKind` per entry pattern |
| U-K22 | VG13: `callKind` for a `$` caller fact of a TAINT `$` start (§2.1; round 20: a FLOW `$` start takes LX, U-K15) | (a) adopt `exact_into`: `wo` at `src`, or below it with an admitted first accessor (PROVED `exact_call_wo`); (b) keep `rw` for every such fact (a known loss of `wo`) | (a): CT6 (the same `$`-start claim gives `wo` at a cut); LX6 |
| U-K23 | LX at a cut (§1 CT6x, CT8x; §5.1 LX-C2): a `$/E` fact of a FLOW `$` start, `E ≠ ∅`, gives `rw` at a field-limit cut | (a) adopt CT6x, CT8x: the cut is where NZE5 loses `{h}`, and the caller sees only the stored row; (b) keep CT6 `wo` for every `$/E` (NZE5: NZ1 then stores a false `wo`, which ES3 reads) | (a): NZE5, LX2 (`wo` on `Inst(∅)` is false); NZE4, LX1 stay `wo` |

User words that started rules (the spec states the rules without them):

| Round | Rule | User words |
| --- | --- | --- |
| 2 Dec | K.2 verdict | "can we have `.*` at the demand layer on the later runs?" |
| 8 | the pair kind | "it is not [any] but [any-ro]" |
| 8 | §6 cover lift | "`ret.[rw-any]` definitely covers the `ret.f.[ro/wo/rw-any]`. But it is not obvious that `[ro-any]` covers the `ret.f`" |
| 9 | §5.1 NZE | "we should fix NZ. Provide an examples for the NZ section, which will highlight the discovered gaps" |
| 10 | NZ-R1-NZ-R3 | fix NZ, never the statement rules |
| 25 | U-K16: NF1, SC1-SC3 | "Ok, thus: 1) Let's properly design the fix during the 1->2 handoff 2) Fix the initial emission rules, since we don't need to emit such twins anymore" |
| 26 | U-K16: NF1 and SC1 stand; G1 later | "Ok, my decision is: pick fix and remove twins. We will fix stirling issues later"; "Not implement. We are writing a spec now" |
| 27 | compaction; U-K25 opened | "We need to compact and condence the spec: 1) Remove all staled/resolved/non-needed anymore references/blocks 2) Move out all historical background into a separate file. Keep here an actual spec only" |
| 28 | U-K24 (a): ES2 stays; PO-E2-4 without the FLOW form (spec §4.2.2); U-K26 opened | "U-k24 -- select a. ES2 stays and must be proven (we definitely can prove it)" |
| 28 | U-K25: only a run-2 carry answer; the code read shows that NZ4 has no carry input (spec SC-C3) | "U-k25 -- this is a special run-2 case, which result from a special run-1 rules. So, it shoudn't touch any rules which may affect later runs" |
| 29 | EA1 (spec §4.4) | "The most important part is initial fact emission. Consider x.f.[rw] demand and x.* added fact. What fact is emited?"; "I think that we need a new emission rule: if we have a x.f.something demand and we have x.* (strictly below) added fact, we should emit x.*" |
| 29 | IA1-IA4 (spec §5.2) | "Note that if we update emission rules, we also need to update summary intersection rules"; "Yes, write the rules to the spec" |
| 30 | U-K26 (d): EA1 alone; ES2 takes no extra condition | "U-K26 -- select d" |
| 11 | ES1 | "it is always sound to start with `x.$` whenever we have a `x.[ro-any]`" |
| 12 | ES2 | "`[ro-any]` after forward means we only read from location, but have no missed writes. Therefore, if we have a T demand for the next iteration, the only suitable fact is `$` (otherwise write required). Also, if we have some flow, the Flow demand would exist (or a corresponding Flow summary record)." The cells ES2a, ES2d, ES2f were the user's cases 2.2, 2.3, 2.1 |
| 13 | §4.2.1 | "check that `$` premise summary can be applied to the MUST fact" |
| 15 | ES3 | "It seems that we don't need a `$` companion for the any-wo demand" |
| 16 | U-K20 (a) | "we still need `$` companion for the rw" |
| 19 | NZ1, NZE4 | "NZ1 -- why new out is not wo-any? NZE4 -- why not wo-any?"; "NZ3-6 -- provide a concrete edges, not a large text blocks or references" |
| 20 | U-K15, LX | "If we have x.$ -- ret.f.[wo-any], this means that the analzyed code simply prepend a bunch of fields before the x object. Thus, when we turn into x.* we are remain correct with wo-any. The key is the summay application point: we should work similar to C2 -- torn wo into rw at the caller side, if we lose the exclusion" |
| ro-any record (U-RO2) | the key rule | "produce `y.[any-taint]` NORMAL" |
| earlier | Q-E1 (a) rejected | "it is not true that nothing changes in initial emission" |
| 40 | kinds in the fact (§8.2, B8) | "ro/wo/rw are a new kinds (instead of any). We should handle them as any other kind -- keep inside the fact" |
| 40 | no new subsumption rule (§6, LJ4) | "demand edge subsumption is not obvious. Do we have similar subsumption rule right now? If we don't have similar rule -- we shouldn't add a new one and we must kepp the both edges" |
| 40 | delivery of a join (DV1) | "According to our spec, whedn we promote ro -> rw, we must redeliver the edge" |
| 40 | Q-A, Q-B (§6) | "Q-A -- join into single rw row / Q-B -- keep both" |

## 3. Round log

Round 6 (one statement per row): TR6', BR4', CL7' and KI2' are split from TR6, BR4, CL7 and KI2.

Round 7 (concrete rows): SR2, TR11, BR8, RV3 and CL14 are "does not occur" notes under their tables; CA3 is the
`SAVED_OPPOSITE` read that occurs (a `wo` view read from above); W3' is split from W3 (the GROUP-mark start).

Round 8 (demand kinds, normalization, cover lift): new DK1-DK4 (§4); XR1-XR3, R1-R4, A2, RF1, RF2 (§5); NZ1-NZ6
(§5.1); LF1-LF9, ST6a-ST6d, ST7a, ST7b, ST9a, ST10, ST11, LJ1-LJ10 (§6); HN1-HN6, DC1-DC14, PD1-PD7 (§7.3);
U-K14-U-K16, P-K5, M11, B14-B20. Changed: ST5-ST7, TR3c, BR7c, DS8, DS15, K.2 verdict 1, NK1, DV-N3, DV1.

Round 9 (NZ examples): NZE1-NZE8 (§5.1), `nz4_read_not_ro`, B21. U-K15 and U-K16: open, NZ fix under design.

Round 10 (user: fix NZ, never the statement rules): NZ-R1-NZ-R3 (§5.1). TR3c, BR7c, DS8, DS15, K.2 verdict 1, the
FLOW D row call case, DV-N3, LF6, M10 and the soundness row no longer depend on U-K16; U-K16 (a) and (c) withdrawn.

Round 11 (`$` start at an `[ro-any]` entry): §4.1 ES1, ES-S1-ES-S5, INV-M, ES1a-ES1g, ESE1-ESE5, ESD1-ESD4; U-K17, B22,
B23; DK2 and PD5 point to ES1; Lean §14. Notation, Kinds and §1-§3: VERIFIED (user), not changed.

Round 12 (TAINT `[ro-any]` entry): §4.2 ES2, E2-S1-E2-S3, PO-E2-1-PO-E2-7, ES2a-ES2g, ES2E1-ES2E5; U-K18, B24.
Round 13 (U-K18 (a) DECIDED): ES2d `x.p.$(markT)` for a must added fact; §4.2.1 C1-C5 (a `$` premise row applies to a
must fact; CURRENT at a TAINT STAR entry), MA1-MA6; PO-E2-8; the ES2 rule block names the TAINT STAR-entry start (a
correction, no cell change); U-K19 (K.5 NK1 conflict) open.
Round 14 (user: "revisit the section 4. I see no updates in the tables"): the §4 rule block, the FLOW matrix (ES1
column), a new TAINT matrix and TAINT position table (ES2 column), the FLOW position table (ES1 cells) and DK1-DK4 now
show the ES1 and ES2 starts; Q-E1 scope; ES2b layer = the layer of the added fact; §8.1 emission row, §8.5 DV-E, PD5,
R3-5.
Round 15 (user: no `$` companion for a `[wo-any]` demand): §4.3 ES3, E3-S1-E3-S4, ES3a-ES3e, ES3E1-ES3E3, E3D1-E3D3;
the §4 rule block, both position tables (`wo` and `rw` columns apart) and DK1-DK4 (a `wo` column); §8.1, DV-E; U-K20.
Round 16 (U-K20 (a) DECIDED; user: "revisit section 4 for the remaining gaps"): ES3 DECIDED, `[rw-any]` keeps the
companion; EM1 (the starts grow with the entry kind) with its check table; the C2 contract paragraph (B25); EX1-EX5
(field limit, STATIC, ZERO, group marks, B must); Q-E1 cells PROPOSED and its TAINT scope; ES1g, ES2g, ESD2, E2-S2,
PO-E2-7, U-K19 consistent with ES3.
Round 16, part 2 (user: "revisit all section before the 4 for the remaining gaps"): §12.2 VG1-VG15, with no edit of the
VERIFIED part; U-K21. §5.1 NZ4, NZE6 and the "does not occur" list, and §8.2 (now two readers: the key rule and C2),
are consistent with ES2 and ES3.
Round 17 (user: "Fix gaps"; U-K21 DECIDED): VG1-VG3, VG7-VG11, VG15 applied in the VERIFIED part; the Notation row "must
start of the added fact" and K.5 dropped (content: §8.2, PD7); VG12 withdrawn; VG13 proposed as `exact_into` in §2.1
(CA15-CA18, U-K22; Lean: `exact_into`, `exact_call_wo`, `exact_star_call_not_wo`, `exact_call_not_ro`, 150 theorems,
`lake build` passes); VG14 proposed as the K.4 entry-kind text (VK1-VK4; the frozen store per run is VERIFIED). §10 open
questions get the column "Preferred by the examples".
Round 18 (user: "Q-E1 -- b, U-K5 -- b, U-K9' -- a"): the three DECIDED; U-K8 (a) void, so (b) is recorded as their
consequence. §4: the Q-E1 cells go back to the must start; the Q-E1 table is a record. TR7 label (U-K5 (b)); §8.4 Q1,
Q5 stay; §8.5 DV-N accepted with B9 first and U-RO1 open.
Round 19 (user: "NZ1 -- why new out is not wo-any? NZE4 -- why not wo-any?"; "NZ3-6 -- provide a concrete edges"):
§5.1 NZ1 option (c), PROPOSED (NC1-NC5, NC-S1, NC-S2, conflicts NC-C1-NC-C3; U-K15); NZ1b; NZ3a-NZ3f, NZ4, NZ5, NZ6a,
NZ6b with one concrete edge each; NZE4, NZE5 cells with (c) and the ES3 reader.
Round 20 (user: "NZ1 ... when we turn into x.* we are remain correct with wo-any ... turn wo into rw at the caller side,
if we lose the exclusion"): U-K15 DECIDED (NZ1 keeps the kind); option (c) and NC1-NC5 of round 19 replaced by LX
(LX1-LX6, LX-S1, LX-S2, LX-C1-LX-C3); §2.1 `callKind` case for a FLOW `$` start, CA19; §1 CT6x, CT8x PROPOSED (U-K23,
the cut in NZE5); U-K22 narrowed to TAINT `$` starts; NZ1, NZ1b, NZ-R2, NZE4, NZE5, ESD1.

Round 21 (user: "compact and condense the spec"): the history moved to this file; §10.2 gives each open question a
motivating example.
Round 22 (user, 4 Dec: "U-K23 - a, U-K22 - a, U-K17 -- didn't get the provided options. We need analyze with $, then
normalize summary to *, U-K19 -- a, U-K14 -- didn't get the example. For example, it is hard to read path1 and 2, U-K16
-- again, example is hard to understand. We have FLOW start for the TAINT entry (this is impossible)?, U-K3 - a, U-K7 -
a"): U-K3 (a), U-K7 (a), U-K17 (a), U-K19 (a), U-K22 (a), U-K23 (a) DECIDED; CA20 (§2.1); CT6x, CT8x DECIDED; ES1
DECIDED in §4; RF1, U-K14 and U-K16 rewritten with one method each and the FLOW form at a TAINT entry explained
(`RestrictedInitialPolicy.kt:77-79`, CURRENT).

Round 23 (user, 4 Dec: "U-K14 - a; U-K16 -- please, analyze why do we need a Flow twin for the Taint demand? Why we
can't guarantee that if need a Flow, then the required Flow demand should exists? Or maybe we use twins to fix some
another issues?; U-RO1 -- a. According to our previous decisions, we shouldn't lose source/sink pairs, but it is ok to
lose a route. Here we can't miss a source, so everything remains correct; U-K6 -- revisit SA rule. Do we have any
examples, which still require an SA rule, or everything works correct under the current rules and we can drom SA?;
U-RO4 -- am i right that the question is about: is it ok that we have an examples, which are not fixed by the designed
rules? If so, yes, it is ok that some examples are still not fixed, especially the loop cases"): U-K14 (a), U-RO1 (a),
U-RO4 (a) DECIDED; P-K5 and B19 removed; U-K16 gives the reason for the FLOW twin (TW1-TW5, E19 of 8 Nov) and option
(c); U-K6 gives an example that needs SA1 (a covered reply of an `rw` row) and B26.

Round 24 (user, 4 Dec: "U-K6 - a"; "U-K16 -- is this a run-1 (run-2) statics handling special behaviour? Or this is a
general case? We need to clarify (prove) first: when we must to emit a flow twin for the taint demand, and when we
don't need it"): U-K6 (a) DECIDED. U-K16 rewritten: claim TN (when the twin is needed), the C2 cells C1-C16, Role 1
(same call, N actual) and Role 2 (N FLOW records of a D actual), and the measurements of proto/flow-twin-20261204: the
only measured need is the twin of a static D actual in backward run 2 (E19, E20, the B2/F3 test, 4 Stirling results);
option (d) added (the twin only for static actuals in backward run 2).

Round 25 (user, 4 Dec: "Am i right that we can solve this issue during the run-1->2 handoff?"; "Please, analyze and
explain the root cause. If the root cause was special static handling in run-1, the fix during handoff should be
enough"; "Do we have any cases except static field overwrite with null/const?"; "Ok, thus: 1) Let's properly design the
fix during the 1->2 handoff 2) Fix the initial emission rules, since we don't need to emit such twins anymore"): the root
cause of the twin need is the run-1 static walker (spec §7.4 SCR1-SCR3: an instance value gets an abstract FLOW start in
run 1, a static value only the concrete run-2 carry); E20 (loop blocks, a static write of a source value, a getter read)
is a second case, not a null/const overwrite. U-K16 DECIDED: NF1 (C2 gives no FLOW form) and SC1-SC3 (C2 reads
the static carry with the mark `*`; C5 as CURRENT). The slot pair SC' (one abstract pair per slot for C2 and C5) was
built first and rejected: Stirling run 6 times out at the static configuration setters. U-K16 (round 24 form) moved to
§9. New: U-K24 (ES2 lost the twin discharge of PO-E2-4); G1 (a Stirling run-7 storm at `decodeMimeHeader` in 3 of 11
twin-off launches, 0 of 13 twin-on launches of the same code, p ≈ 0.08): NF1 waits for it. Correction (user
question, round 25): a twin adds work in every run (G1b); the storm is a fixed-size run-7 event (G1a), so the twin is
not shown to cause it.

Round 26 (user, 4 Dec: "Ok, my decision is: pick fix and remove twins. We will fix stirling issues later"; "Not
implement. We are writing a spec now"): NF1 and SC1 stand in the spec without G1; G1 stays open as later work (spec
§7.4 G1a-G1f). G1f records the effect of a storm launch today: run 9 stops at the time limit and 2 results and 2
provisional ones are lost; 2 more full SC1 + NF1 launches had no storm and kept every result and route (twin off: 3
storms in 13 launches). No engine change.

Round 27 (user, 4 Dec: "We need to compact and condence the spec: 1) Remove all staled/resolved/non-needed anymore
references/blocks 2) Move out all historical background into a separate file. Keep here an actual spec only"): no rule
change. The spec keeps the rules in force, their CURRENT/NEW labels, Lean names and code sites, and the open questions.
Out of the spec:

* decision tags in rule rows and headings (`DECIDED`, `U-K…`, `U-RO1`, `Q-E1`, round numbers): a decided row is now
  CHANGED or NEW; the decision and its user words stay in §2 here;
* text moved word for word to §10 here: the §7.4 root cause, the SC' paragraph, the gate table and G1a-G1f (§10.1); the
  spec §10 decision table, the round-25 U-K24 text and P-K1..P-K3 (§10.2; P-K1, P-K2 answered there, P-K3 an
  unscheduled proposal); the project examples E5, E6, E8, E9 with prototype data (§10.3); the N2 proposal of §8.6
  (§10.4); the round-25/26 NF1 table (§10.5); the old PO-E2-4 row (§10.6); the NZ-fix requirements of round 25 (§10.7);
  B26 (§10.8);
* the "Proposal" column of §8.7 (every row was "keep").

Rewritten in the spec: the header (status, requirements, summary); the NF1 table (rule facts only; data in §10.5); the
SC section (rules, claims, risk, code site); NZ-R1..R3 (status only); DV-F and DV-S, the NF1 and SC1 deviations, are
new rows of §8.5; MR1 states in §8.6 the must-store fact that RF1 and ES-S5 cite (it was N2b of the N2 proposal).
G1a-G1f of round 26 are now §10.1 here.

New open question U-K25 (found in the compaction read): NZ-R1 (no FLOW D STAR fact in a restricted run) was stated as
met by "the NZ fix" in K.2 verdict 1, TR3c, BR7c, DS8, DS15, NZE6a, DV-N3 and M10. With NF1 the FLOW-form input of NZ4
goes, but the static carry keeps one (SC-C3): a FLOW `$` start of run 2 with the carry exit `S.p.$`. The spec rows now
name this exception and point to U-K25 (spec §10.2): (a) NZ4 gives `[rw-any]` D; (b) a read below a FLOW D STAR fact of
a restricted run is `rw`. Preferred (b). The question waits for the user.

Round 28 (user, 4 Dec: "U-k24 -- select a. ES2 stays and must be proven (we definitely can prove it)"; "U-k25 -- this
is a special run-2 case, which result from a special run-1 rules. So, it shoudn't touch any rules which may affect later
runs"):

* U-K25 is closed without a rule. The code read shows that the case does not occur. C5 builds the carry pair from the
  premise after NZ1: `retainSummary` normalizes the FLOW pair at `BlockRunState.kt:921` before C5 at `:946-951` (the
  loop path at `LoopConsumerObservation.kt:77`), and a FLOW premise has a FLOW tree (K6, `checkKinds` `:731`). So a
  FLOW `$` carry start reaches `staticCarry` (`DemandStore.kt:253`) as `S.p.*/∅`, and the carry exit is STAR. The
  round-27 SC-C3 (the exit `S.p.$`) was an INFERENCE from the C2 side, and it was wrong. NZ-R1 holds in every
  restricted run (spec §5.1; SC-C3 VERIFIED). No rule changed, so no rule of a later run changed. The U-K25 notes in
  K.2, DS8, DS15, TR3c, NZ4, NZE, LF6, DV-N3 and M10 are gone; B21 is removed; B14 is now a count (expect 0).
* Before the code read, a carry-local rule was designed for the user's U-K25 words (SC4, §4.9 here). It is not needed.
* U-K24 (a) is applied: ES2 stays. Spec §4.2.2 derives PO-E2-4 without the FLOW form by induction over the runs
  (PO4-1..PO4-7): the run-1 FLOW policy start covers every run-1 TAINT start (VERIFIED); statement edges keep the cover
  (INFERENCE); HZ1, the pair exits, C2 and C5 keep it (VERIFIED); a `$` exit and a mark change give no `ro` consumer
  pair (VERIFIED). The induction breaks at the TAINT-only edges. E2V1 is the shape: a same-mark conditional source
  with a sub-path condition gives a TAINT `[any]` pair at `ret` and no FLOW entry at or above it. A STAR added fact at
  `ret` gets a TAINT start and no FLOW start, its `ro` pair at `y.h` has no cover, and ES2f loses the route
  `a.h.q` → `r.f.q` (INFERENCE, not traced). A selected-mark cleaner (CL7) also breaks PO4-2, but its consumer passes
  the same cleaner and joins its `ro` leaves into `rw` (INFERENCE).
* Considered and not used for E2V1: a CL7 shape (the consumer re-widens, see above); a conversion (the exit mark drops
  the consumer leaf, PO4-7); a `$` producer start (a `$` exit leaves no `[any]` leaf, PO4-6); a FLOW must record after
  HZ1 (the TAINT D leaf goes too, PO4-3).
* New open question U-K26 (spec §10.1): (a1) ES2 reads `ro` only from a TAINT pair with a FLOW cover in the same store
  (preferred); (b) withdraw ES2; (c) keep ES2 as written and accept E2V1.
* The spec text before this round: §10.9 here. No engine change; no Lean change (150 theorems).

Round 29 (user, 4 Dec: "I think that we need a new emission rule: if we have a x.f.something demand and we have x.*
(strictly below) added fact, we should emit x.*"; "Note that if we update emission rules, we also need to update
summary intersection rules"; "Yes, write the rules to the spec"):

* Evidence before the rule (`docs/design/any-kinds-e2v1-trace-20261204.md`; `proto/flow-twin-20261204`):
  * The E2V1 engine trace (a wrapped variant: `k` stores `m`'s result in `w.f`; limits `1,1,2,3,4`). CURRENT keeps the
    route only through the FLOW form of `m`'s TAINT start, which comes from the TAINT-only `cond` edge. `k` has no FLOW
    pair in CURRENT either: in B run 2 its FLOW fact `r.*/∅` lies above `m`'s FLOW entry `ret.f`, and C2 gives a STAR
    added fact above an entry no start. NF1 + ES2: ES2f at `k` in F run 3, the report is empty. NF1 alone: empty too.
  * The plain shape (the same code without `cond`, `401e9f1e6`): CURRENT loses a true route (empty report), and so does
    NF1 + ES2. The cut: `emit` gives none above an entry (`:53-63`), and `satisfies` does not let a STAR caller fact read
    a deeper premise (`Reference.kt:189-191`).
* The rule (the user's words above; "strictly below" = the entry is strictly below the added fact): EA1 (spec §4.4).
  A STAR added fact `x.q.*/excl` above an entry `x.p` (any tail except `[any-taint]`, any kind) whose exclusion admits
  `first(p after q)` gets the start `x.q.*/∅` at its own path. It reads no kind: a `$` start at `x.q` would miss a write
  below `x.q` (EAV1). The caller reads the rows at its own premise, so §2.1 does not change.
* The intersection (spec §5.2): IA1 the C5 image accepts the start above its entry; IA2 the row keeps its premise, and
  the conclusion is restricted by the exit only; IA3 the pair lookup by start path takes the entries below the start
  too; IA4 (CURRENT code) the hand-off exit is the start. A narrowed premise (`x.p.*`) would not be read by the caller
  (CA13). The proto needed four code sites: the `emit` cell, the entry trie DFS for a STAR added fact
  (`FrozenDemandTrie.kt:131`), `canEmitInitial`/`canStoreInitial`, and `byEntry.around` at `DemandStore.kt:79`,
  `:247`. With the emission part only, the start ran and derived `y.h.[any]` D, but no row was stored.
* Measured (`96a8a7cbb`, `-Dopentaint.protoAbove=1`; arms CURRENT, NF1, NF1 + ES2; shapes direct, wrapped, plain): all
  nine runs confirm the route. Without the rule: CURRENT loses plain; NF1 loses wrapped; NF1 + ES2 loses wrapped and
  plain. The proto has no ES1 (B28).
* U-K26 (spec §10.1): option (d) EA1 alone is added and preferred; (a1) stays as a fallback. The §4.2.2 induction
  break ("a STAR added fact at `e` meets no FLOW entry strictly below `e`") is gone with EA1 (INFERENCE in general;
  MEASURED on E2V1).
* New rows: DV-A (§8.5), the §8.1 emission and intersection rows, B27-B29 (§12). No engine change on
  `saloed/bidirectional`; no Lean change (150 theorems).

Round 30 (user, 4 Dec: "U-K26 -- select d"):

* U-K26 is closed with (d): EA1 alone (spec §4.4) gives the consumer TAINT STAR start of an uncovered TAINT `[any]`
  pair its FLOW cover, from the same added fact, so ES2 takes no extra condition. (a1) (the C2 index reads `ro` only
  from a covered TAINT pair), (b) (withdraw ES2) and (c) (accept the E2V1 loss) are not adopted.
* Spec changes: the U-K26 section leaves §10 (G1 is now spec §10.1); the header, the §4.2 status, NF1f, DK1, PO-E2-4,
  the §4.2.2 blurb, EAD3, DV-E and B24 cite the decision; the E2V1 arm row "NF1 with ES2 and U-K26 (a1)" is removed.
  B24 now counts the TAINT STAR starts from an uncovered TAINT `[ro-any]` pair that get no FLOW start from the same
  added fact (expect 0): the general cover claim of spec §4.2.2 is still INFERENCE. The removed text: §10.10 here.
* No engine change; no Lean change (150 theorems).

Round 31 (user, 5 Dec: "Now, we need to finalize the spec 1) Condence and compact. We must ensure that the spec have no
redundant parts 2) Ensure the spec is self contained and consistent 3) Write all the required proofs. We must prove the
new ruleset consistency"):

* Proofs: a new Lean module `spec/lean/ApSpec/AnyKindsEmission.lean` (42 theorems, imported by `ApSpec.lean`; axioms
  `propext`, `Quot.sound` only). It models `RestrictedInitialPolicy.emit` (`primaryCur`), `emitAdmissions`
  (`admissionsCur`), the NEW starts (`admissionsNew`: EA1, ES1, ES2, ES3, NF1), the C5 image (`imageCur`, `imageNew` =
  NF1 + IA1), the IA3 look-ups and the `satisfies` gate (`reads`). PROVED: the C2 contract as "covered or served"
  (`c2_contract_new`), EM1 (`em1`, `em1_join`; before: a finite check, not a Lean theorem), DK3 (`new_covered_by_current`,
  `ea1_current_none`), IA1 (`emit_in_image_new`), IA3 (`image_cur_lookup`, `image_new_around`), the caller reads every
  NEW start (`emit_new_readable`), the PO-E2-4 cover step with EA1 (`taint_added_flow_cover`, `ea1_covers_taint_star`).
  VECTORS: `c2_contract_current_gap` (EA-S5), `ea1_not_in_current_image` (EAD4), `ea1_lookup_prefixes_misses` (IA3),
  `entry_start_unreadable` (IA2), `ea1_dollar_vector` (EAV1, EA-S4). Found while modeling (CURRENT, VERIFIED by code
  read): the mark-`*` companion of a TAINT entry is not in that entry's C5 image (`renderedMark`), so it binds only to
  a FLOW pair (`companion_taint_not_in_image`; spec IM1).
* Compaction (spec §4): one `emitNEW` block replaces `emitNEW`, `emitES1`, `emitES2`, `emitES3` and `emitEA1`; the §4
  matrices carry every cell, so the separate cell tables of ES1, ES2, ES3 and EA1a-EA1f go (EA1g, EA1h stay); the DK
  table, the EM1 table and the C2 contract paragraph become one table of laws (C2K, EM1, DK1-DK4, RD1, IM1) with their
  Lean names; the E2V1 arm table keeps CURRENT, NF1 + ES2 and NF1 + ES2 + EA1; the §4.2.2 break paragraph and its EA1
  paragraph become one. Round tags leave the spec body. The §4.2.1 steps C1-C5 are renamed MP1-MP5 (they collided with
  the C2 and C5 checks). The removed text: §10.11 here.
* Self-contained and consistent: the C2 contract is stated in the spec (C2K; ap.md §6.3 states only the literal cover,
  B25); `A2` (defined only here, §5 round 8) is replaced by its content in ES-S5, RF1 and RF2; the NF1 formula of
  `canStoreInitial` names IA1; the stale references ES1g, ES2g, ES3e, C3, C4 are fixed; §11 lists the new module and
  M12 (its model differences); the Lean comments of `AnyKinds.lean` cite the current section numbers, so B11 goes.
  Labels move to PROVED where a theorem now covers them (C2K, EM1, DK3, EA-S1, EA-S2, EA-S4, EA-S5, EAD4, E3-S1, IA1,
  IA2, IA3, NF1f, PO-E2-4 step).
* No engine change; no rule change.

Round 32 (user, 5 Dec: "1) CA18 -- why not ro?", then "Ok, fix"):

* CA18 (§2.1) was `rw` from the round-17 reading of a `$` caller fact on `Root` (`exact_call_not_ro`). Round 20 (LX)
  moved the FLOW `$` start to the re-keyed reading (`a.$/E` is `a.*/E` of `x.*/∅`, since NZ1 re-keys every FLOW `$`
  start before the store), but only in the `wo` branch of `callKind` (CA15, CA16, CA19). On `Inst(∅)` CA18 is CA1:
  `y·rest` comes from `p.f·rest`, so `ro` holds; the Root vector refuted an instance that no stored FLOW claim uses.
* Fix: `callKind` gets the `ro` case "a `$/E` fact of a FLOW `$` start at `src`, read as `a.*/E` (LX): `E ⊆ rowExcl`"
  (`cover_at`; new Lean `flow_dollar_call_ro`, 151 theorems, no axioms). CA18 → `y.[ro-any]`. New row CA18': the TAINT
  `$` start (not re-keyed, `Root`) stays `rw` with `exact_call_not_ro`. Follow-ups: NZ1c (NZ1 keeps the `ro`), the §5.1
  note "NZ1 with an `[ro-any]` leaf does not occur" goes, LX code/LX7/LX-S1/LX-S2/LX-S4/LX-S5, INV-M (CA18 moved),
  PO4-6 (a `$` exit comes from a TAINT `$` start), the NZ step table. The Lean comments of `exact_into`,
  `exact_call_wo` and `exact_call_not_ro` now name CA20 and CA18'. Readers of the new `ro`: the key rule and ES1, so
  more key-rule firings (DV-N) are possible; no count changes (R0). The removed text: §10.12 here.
* No engine change.

Round 33 (user, 5 Dec: "Write a precise lean definition for the facts: include layer, exclusion, field, marks and
everything we need to precisely match the real facts / Then: / 1) Write a formal definition for the following operations
wrt the spec/any-kinds.md: / 1.1 Initial fact emission (demand edge + added fact -> initial fact) / 1.2 summary
intersection (including summary normalization)  (demand edge + summary edge  -> published summary) / 1.3 summary
application (fact + summary edge -> result fact) / 2) Verify that all the examples from spec/any-kinds.md really match
the rule formal definition from (1) / Stay precise in fact/edges and operations defifnitions."):

* New Lean modules `ApSpec.AnyKindsOps` (definitions: the fact leaf, the engine trees `Reach`/`FlowTree`/`TaintTree`
  with group keys and `mergeAddDelta`, and the three operations in a CURRENT form transcribed from the engine and a NEW
  form) and `ApSpec.AnyKindsOpsExamples` (125 theorems by `decide`; axioms `propext`, `Quot.sound` only). Spec §11.1 lists
  them and the ten differences X1-X10 that the checks give; X1 (CA14) and X2 (`callKind`) are in the VERIFIED part
  and are reported only. No example text changed in this round.
* No engine change; no rule change.

Round 34 (user, 5 Dec: "Add a new section with the fix proposal for all X entries. Provide a full example, not only a
reference, so it would be easy to read."):

* New spec §11.2: one PROPOSED fix per difference X1-X10, each with the code of the caller and the callee, the facts,
  the rows and the pairs, the spec value, the engine value and the proposed text. No rule or example text of the spec
  changed in this round.
* Found while writing the examples (VERIFIED by code read): the engine keeps a TAINT must fact through a D row in the
  D layer (`EdgeApplication.kt:155`; X1 adds MD8 to the K.2 MD table); a FLOW `$` demand entry does not occur in a run
  (`DemandStore.add` `:453-455`, `validateIncoming` `:101-105`; X3); a stored FLOW STAR entry has `∅`
  (`DemandStore.add` `:443`; X4); the gap X2 covers every `[any]` caller fact through a STAR-target row (proposal
  `moveKind`, MV1-MV9, the call form of TR6 and TR6').
* No engine change; no Lean change.

Round 35 (user, 6 Dec: "Apply X1, X2 / X3 -- looks unsound, please verify the proposal / X4 -- fix emission. emit(x.f.*/{h}, x.f.h.*/∅) -
should be none / X5 -- apply / X6 -- apply / X7 -- didn't get why we have ret.$ fact. We have not Flow demand. So, which
rule forces us to emit Flow companion? / X8 -- please verify again. The proposal may violate some rule. I can't
understand why it is correct to emit none / X9 -- apply / X10 -- apply"):

* Applied to the spec and the Lean model: X1 (§2.2: LD1 is FLOW only, a TAINT must fact keeps its tail and exclusion
  in D; CA14, CA14', CA14b, CA14c replace CA14; MD8 in the K.2 MD table), X2 (§2.1 `moveKind` and MV1-MV9; INV-M rows;
  the identity condition of the row is the K.2 one, "N, or D in a restricted run", as for a STAR caller fact in
  `callKind`), X4 as EE1 (§4.5: `entryExcl`, the intersection of the entry exclusions as the producer leaves made them,
  a payload of the pair (PD1) and of the C2 entry index (PD5); HN7; the start stays `x.p.*/∅`; EE-S4: no producer leaf
  was found that gives a FLOW STAR entry an exclusion, so EE1 may change no run), X5 and X6 (ES2E3, ES2E4), X9 (LX6),
  X10 (§5.1 NZ5c, `cutC5`, C5C1-C5C7; the §5 and §5.1 blurbs).
* X3 verified (a helper traced every C2 entry source, code read): the round-34 cell none breaks C2K; no FLOW `$` entry
  reaches C2 in a run, for the run-2 static completion only by the run-1 shapes (no check). Revised proposal: the
  invariant INV-F$ and C2K without the `:22` exception (§11.2).
* X7 answered: the companion comes from CURRENT `emitAdmissions` `:80-84` (the "conditional EXACT/FLOW prefix probe" of
  `spec/non-empty-may.md` §3.3), which does not read the entry mark; NF1 copied it. At a TAINT entry C5 drops its rows
  (IM1), and a dropped row is not stored and makes no record (code read: `retainSummary`, `RecordStore.persist`).
  Proposal CP1: the companion only at a FLOW entry (§11.2).
* X8 verified: the round-34 none is the CURRENT gap EA-S5 (C2K fails), not a proposal; NEW: EA1 `z.*/∅` N; the same code
  in NEW gives `r.$(markT)` D, which needs no start (C2K). Revised proposal (§11.2).
* Lean: `moveKind` (in `callKind`), EE1 in `emitNew`; 129 example theorems (`mv1_mv4`, `mv5_mv7`, `mv8_mv9` replace
  `star_row_any_caller_rw`; new `ca14b_ca14c`, `nze6c_new`; `flow_below_run2` and `c5_cut` extended); axioms
  `propext`, `Quot.sound`. The replaced spec text: §10.13. No engine change.

Round 36 (user, 6 Dec: "X3 -- how is it possible that $ Flow never reaches the C2? We emit $ flow, we propagate $, so it
can reach the C2 / X7 -- add a concrete examples: demand, added fact, emission / X8 -- add examples"):

* X3 answered (code read): a propagated FLOW `$` fact reaches C2 as the added fact at every call (XF2), and on a static
  field as an entry through the run-2 static carry (`staticCarry` `DemandStore.kt:403-408`), but there only against its
  own `$` leaf (XF6). The hand-off makes no FLOW `$` entry: a D row turns a FLOW `$` caller fact into `[any]`
  (`EdgeApplication.kt:81`, `:101`, `:109`, `:117`), `normalizeFlowSummary` re-keys FLOW EXACT rows to STAR before the
  store (`BlockRunState.kt:921`), only D rows are handed off (`selectedForHandoff` `Demand.kt:136-140`), and a FLOW `$`
  entry would stop the run (`DemandStore.kt:454-456`). Round 35's "no FLOW `$` entry reaches C2" was too strong; INV-F$
  is now stated for the pair (a FLOW `$` entry with an `[any]` added fact). Program and steps XF1-XF7 in spec §11.2.
* X7: examples CP-E1-CP-E7 (demand, added fact, CURRENT, NEW, CP1, the companion row at C5). Correction: round 35's
  CP-S2 said C5 drops the companion's rows at a TAINT entry; that holds in NEW only. CURRENT stores them, re-keyed by
  NZ1 as `x.p.*/∅ → …`, through the FLOW-form clause of `canStoreInitial` (`:123-126`), which NF1 removes. The IM1 law
  row is corrected the same way.
* X8: examples EX8-1-EX8-10 (demand, added fact, CURRENT, NEW, the C2K reason), with EAE1 (EX8-10) as code.
* Lean: `x3_flow_dollar_life`, `x7_taint_only`, `x7_cp_cases`, `x7_cp_current`, `x8_above_cases`,
  `x8_current_and_rows`; 135 example theorems; axioms `propext`. The replaced spec text: §10.14. No engine change.

Round 37 (user, 6 Dec: "X3 -- apply / X7 -- am i right that the column after the fix land is CP1? If so, apply / X8 --
if the NEw is the behaviour after the fix lands -- apply"):

* Answers: yes, the CP1 column of the round-36 CP-E table is the emission after CP1 lands (on top of NF1, ES1-ES3, EA1);
  yes, the NEW column of the X8 tables is the behaviour of the spec rules after they land. X8 changes no rule: it fixes
  the NZE6c text, which showed the CURRENT none as the NEW value.
* X3 applied: INV-F$ (spec §4.6, new: the entry sources, the program and XF1-XF7, the `emit` cells, the optional
  implementation check); C2K has no `:22` exception (the cell does not occur); the FLOW matrix cell and the FLOW
  "above" `x.p.$` cell read "none (`:22`); does not occur (INV-F$)"; B31.
* X7 applied: CP1 (spec §4.3.1, new: blurb, CP-S1-CP-S4, ES2E5, CP-E1-CP-E7 with the columns CURRENT / NF1 alone /
  NEW (CP1), the by-entry table, CPD1-CPD3); the Notation row "companion" (VERIFIED part, named by the fix), `emitNEW`,
  the NF1 paragraph and block, DK1, IM1 (now: every NEW start has the entry mark and is in the C5 image), the TAINT
  below `[rw-any]` cell, ES2E5, DV-E, §8.1; B30 (the gate of CP-S3, CP-S4).
* X8 applied: the NZE6c row (§5.1) with the trace below the NZE table; the examples EX8-1-EX8-10 are now EAC1-EAC10
  in §4.4.
* §11.2 removed (all three applied); §11.1 statuses APPLIED.
* Lean: `AnyKindsEmission` gets CP1 (`companionNew` in `admissionsNew`); every proof holds (`c2_contract_new`, `em1`,
  `new_covered_by_current`, `emit_in_image_new`, `emit_new_readable`, `flow_entry_flow_starts`); new `companionNew_sub`,
  `companionNew_flow`, `new_start_mark`, `emit_in_image_new_all`, vector `nf1_companion_not_in_image`: 47 theorems.
  `AnyKindsOps.emitNew` gets CP1 (`emitAdmissionsNF1 … cp1`, `cp1 := false` is NF1 alone for the comparison);
  `taint_below`, `taint_below_dollar`, `es2e5` state the CP1 values. Renamed: `x3_flow_dollar_life` →
  `flow_dollar_entry_life`, `x7_taint_only` → `cp1_taint_only`, `x7_cp_cases` → `cp1_cases`, `x7_cp_current` →
  `cp1_current`, `x8_above_cases` → `eac_above_cases`, `x8_current_and_rows` → `eac_current_and_rows`; `c2Cp1` →
  `c2NF1` (now NF1 alone). 135 example theorems; `lake build` passes; axioms `propext`, `Quot.sound`. The replaced
  spec text: §10.15. No engine change.

Round 38 (user, 6 Dec: "Write a precise lean definition for the facts: include layer, exclusion, field, marks and
everything we need to precisely match the real facts / Then: / 1) Write a formal definition for the following operations
wrt the spec/any-kinds.md: / 1.1 Initial fact emission (demand edge + added fact -> initial fact) / 1.2 summary
intersection (including summary normalization)  (demand edge + summary edge  -> published summary) / 1.3 summary
application (fact + summary edge -> result fact) / 2) Verify that all the examples from spec/any-kinds.md really match
the rule formal definition from (1) / Stay precise in fact/edges and operations defifnitions."):

* The round-33 model was read against the engine (facts and C2; C5 and the store; application and the hand-off). The
  model now follows the engine path, not `Reference.kt` alone:
  * facts and checks: the canonical TAINT header (`Facts.wf`), `Fact.wf`, `Pat.wfPremise`, `Edge.wf`
    (`CompiledEdge.init`), `Row.wf`, `Pair.wf` (`Builder.add`), `Policy.wf` (the run parity);
  * C2: the field-limit cut of the added fact first (`RestrictedInitialEmission.kt:16`), the run-2 static carry inside
    `c2Cur`/`c2New`;
  * C5: `normalize` (`factsOf`) between NZ4 and the cut, the static carry pair (route 3);
  * application: the engine read `selects` (`satisfyingPart`), the run-1 cover that keeps the tail (`concatProd`), the
    native must-record lanes (the residual lane is D), the B source discharge, the call cut (`Cut.CALL`; NEW
    `limitNew`), `targetFires`;
  * the hand-off: `selectedForHandoff`, `projectSummaryGuidance`, `projectTargetGuidance`, `pairKind`, `Builder.add`
    with the PD1 join and the EE1 meet.
* Every example check of round 37 holds with the engine path. New checks: HS1, DC1-DC14, PD1, PD2, PD5, H4, H5, MA6,
  DS12, MD6, E16 `k(s);`, the NZE6b input, SC2, SC-C2, SC-C3 at the store, the C2 field cut, the run-1 cover, the B
  discharge, the call cut, the read (`read_differs`; `read_sweep`: every small pattern, both layers, every role), and
  the engine checks on the examples (`wf_examples`).
* Differences, spec §11.1, all OPEN with a proposal: Y1 (MD6 needs the TAINT record of DS12; with the FLOW record there
  is no result), Y2 (the run-1 cover keeps a FLOW `$` or must tail: an exception to LD1), Y3 (the read is
  `satisfyingPart`; it differs from `satisfies` in two classes), Y4 (EX1: C2 cuts an added fact over the field limit
  before `emit`). The store model is position-level (M13: the engine merges and covers more; the ST and LF examples
  hold in both). No spec rule changed.
* Lean: `AnyKindsOps` (`Ctx.fieldLimit`; `applyRaw` under `applyCur`/`applyNew`); 153 example theorems; `lake build`
  passes; axioms `propext`, `Quot.sound`. The replaced spec text: §10.16. No engine change.

Round 39 (user, 6 Dec: "Y1 -- apply; Y2 -- ignore for 2 reasons: $ means no fields after it, so {g} holds AND we have
no exclusions in run-1; Y3, Y4 -- apply"):

* Y1 applied: MD6 (K.2) takes the saved TAINT must record `x.[any-taint](markT)/∅ → ret.[any-taint](markT)/∅` N of
  DS12; the row names that the FLOW record gives this caller fact none (`definiteMustPart`). DS12's example: `/∅` D,
  no longer INFERENCE (`ds12_md6`).
* Y2 closed with no change, for the user's two reasons: `$` has no field after it, so `r.$` holds `{g}`; run 1 has no
  exclusions, so the row of the vector does not occur. LD1 (§2.2), DS4 and DS14 stay; `run1_cover_keeps_tail` stays as
  the engine-path vector.
* Y3 applied: §2 names the read, `satisfyingPart` (`definiteMustPart`, `insidePart`, `applicablePart`, `markSubPart`),
  with its two differences from `satisfies` as RX1 and RX2. The sites that cited `satisfies` now cite the engine read:
  §2.1 (the TAINT `$` caller fact, a STAR added fact, CA3, MV9), §2.3 (the key rule block), RD1 (a must start comes
  only from a must added fact, so RX1 does not occur there), E2-S2, the §4.4 blurb, EA-S2, EAD2, SC-C4.
* Y4 applied: EX1 splits the entry (none) from the added fact (cut first, then each cut leaf as its `[any]` D form),
  with the values at `rw`, `ro` (ES1) and `wo` (ES3) entries.
* Lean: docstrings of `ds12_md6`, `run1_cover_keeps_tail`, `read_differs`, `read_sweep`, `AnyKindsOps` (the read) and
  `AnyKindsEmission.reads` (the path gate of `satisfyingPart`); `c2_cut_carry` adds the NEW values at `rw`, `ro` and
  `wo` entries. 153 example theorems; `lake build` passes; axioms `propext`, `Quot.sound`. The replaced spec text:
  §10.17. No engine change.

Round 40 (user, 6 Dec, on the implementation proposal e37712858): "1) ro/wo/rw are a new kinds (instead of any). We
should handle them as any other kind -- keep inside the fact"; on Q1 (the LJ4 lift): "If we don't have similar rule --
we shouldn't add a new one and we must kepp the both edges"; on Q2: "when we promote ro -> rw, we must redeliver the
edge"; then "Q-A -- join into single rw row / Q-B -- keep both":

* The kind is part of the fact (§8.2): in equality, hash, the group key and the result keys. B8 CLOSED. The side map
  of the proposal (its D1) is withdrawn.
* Q-A: at an equal position the kinds join into one row (K.4); a changed kind is a new fact, which the store delivers
  (DV1). ST1-ST5, ST10, ST11 keep their NEW values.
* Q-B: a cover that the kinds do not permit keeps both rows. Applying it to the store law gave two findings:
  * Z1 (order): with the Q-A join, a cover by an `ro` or `wo` row makes the store depend on the arrival order. A row
    that such a row dropped cannot join a later row at its own position: `(0, wo)`, `(1, ro)`, `(1, wo)` give
    `(1, rw)`, `(0, wo)`; `(0, wo)`, `(1, wo)`, `(1, ro)` give `(1, ro)`, `(0, wo)` (`permitted_order_vector`). Scratch
    `#eval` counts on the real order rows (round 40, three rows, every order, claims compared): the per-pair
    permission 36 TAINT and 6 FLOW triples; the round-39 lift-join 30 TAINT triples; the round-40 law 0 and 0 (also 0
    on four rows); CURRENT 0 and 0.
  * Z2 (a soundness gap of round 39): a row without a kind holds the derivations of the rows that it covered (CURRENT
    `subsumes`: STAR `/∅` covers STAR `/{g}` at one path). LF4 and LF5 read the lift from the syntax of that row. The
    round-39 lift-join stored `ret.[ro-any](markT)` after `/{g}`, `/∅`, `[ro-any]` although LF5 gives the `/{g}`
    derivation `rw` (`z2_vector`).
  * Applied store law (§6): only an `rw` row, or as CURRENT a row without a kind, drops a row of another position; an
    `ro` or `wo` row drops no other row; a join that gives `rw` drops the rows that the row covers. It is Q-B with the
    permission read for every derivation that the covered row can hold now or after a later join: only `rw` permits
    every such derivation. It also matches the round-8 user words ("`ret.[rw-any]` definitely covers the
    `ret.f.[ro/wo/rw-any]`. But it is not obvious that `[ro-any]` covers the `ret.f`"). The rows that a per-pair
    permission would still drop (ST6b, ST7a by LF1; ST9b by LF5) keep both rows by Z1 and Z2. The user confirms or
    names another law.
  * ST6-ST7b, ST9a, ST9b: both rows stay (DV-K, new). ST7c, ST7d new. LJ1-LJ4, LJ8 (PD3, HS3) apply only `rw` covers;
    LJ11 (`DiagonalRelations.subtract`) added. The cover lift is gone from K.4, DV1, §8.1, §8.2, ES-S4, E2-S1.
* B17 CLOSED: the `replaceCovered` stores of LJ4 are read; with only `rw` covers no TAINT derivation is lifted into a
  FLOW claim. B16 now measures DV-K.
* Lean: `AnyKinds` §13a (`Kind.le`, `permitted_cover_sound`, `insertKeep`, `insertKeep_rw`, `insertRw`,
  `insertRw_permits`, `keep_both_grows`, `rejoin_removes`, `permitted_order_vector`, `insertRw_order_triples`);
  `AnyKindsOps.insertNew` is the round-40 law, `insertLift39` the round-39 law, `insertCur` written out;
  `AnyKindsOpsExamples`: `nz6`, `st6`, `st7`, `st9` changed, `st7d`, `z2_vector`, the order checks
  `insertNew_order_taint`, `insertNew_order_flow`, the vectors `insertPermitted_order_vector`,
  `insertLift39_order_vector`; `AnyKindsImpl` rewritten for the kind in the tree header. 164 + 159 theorems; `lake
  build` passes; axioms `propext`, `Quot.sound`. The replaced spec text: §10.18. No engine change.

Round 41 (user, 7 Dec, on the open questions O1-O5 of `spec/subsumption-invariant-proof.md` §R7, round 2 of the
subsumption invariant): "O1 -- let's update the LF9 / O2 -- not a question / O3 -- if i understand you correctly: we add
a new subsumption rule for the D layer facts. We don't apply this rule to the N facts, since it may lose the source/sink
pair. If so, let's do it -- add the rule to the spec / O4 -- not a question / O5 -- not a question":

* LF9 (O1): the join of two rows at one position keeps the joined kind when a derivation excludes a mark. K.1 reads
  `conn` as the may union of the derivations; per mark, an excluded mark has the flows of the other derivation only,
  and that derivation holds its kind there (`SubsumptionDelay.join_per_mark`, `lf9_keep_ro`). ST10 gives
  `x.*/∅ → ret.[ro-any]` D, ST11 keeps the stored `ro` row; neither is a DV1 kind change now. LJ2 and DV1 follow. HN3
  stays `rw`: there the pair claims a mark for which the producer row has no flow at all. The subsumption-invariant
  witness K9 becomes EQUAL (round 2: JOIN-ONLY).
* DM1 (O3; reverted in round 42): in the D layer a TAINT must row `p.[any-taint](markT)/E` drops the `[any](markT)` rows strictly below `p`
  through an admitted first accessor (ST12-ST12d). A D must fact is a may fact (K.2, LF8), so it claims every triple of
  the dropped row. Not in the N layer (the user's reason: the N rule can lose a source/sink pair). Not at the same path
  (LJ3, CURRENT, covers the must row by the `[rw-any]` row there).
  * O3 named `[rw-any]` rows below. Applied to the store law, a DM1 for `rw` rows only depends on the arrival order
    (Z1): `ret.f.[ro-any]` and `ret.f.[rw-any]` join into `ret.f.[rw-any]`, which the must row drops; with the must row
    first, `ret.f.[rw-any]` is dropped on arrival and a later `ret.f.[ro-any]` stays (`dm1_rw_only_order_vector`). So
    DM1 drops the `[any]` rows of every kind below, as the round-40 law lets every row without a kind (and every `rw`
    row, ST6d) drop what it covers; it loses the `ro` or `wo` claim of such a row, never a location triple. The order
    check with D must rows passes (`insertNew_order_taint_must`). The user confirms or names the `rw`-only form.
  * The subsumption-invariant witness C10 becomes EQUAL. C4 stays DELAY-KIND: its two D leaves are at one path
    (`ret.h.f.[rw-any](T)` and `ret.h.f.[any-taint](T)/∅`), where LJ3 decides, and they claim the same triples.
* O2, O4, O5: no question (user). No spec change.
* Lean: `AnyKindsOps`: `mergeEqual` (round 41), `mergeEqual40`, `dMustCovers` (DM1), `dropsCovered` (round 41),
  `dropsCovered40`, `insertWith`, `insertNew` (round 41), `insertNew40`; `lift` gives LF9 its covered kind (a TAINT row
  under a FLOW row stays `rw`). `AnyKindsOpsExamples`: `lf`, `st10_st11` changed; `st12`, `insertNew_order_taint_must`,
  `dm1_rw_only_order_vector`, `insertNew40_order` new; the Z1 vector `insertPermitted` and the round-39 law use
  `mergeEqual40`. `SubsumptionInvariant` and `SubsumptionDelay` (`spec40`, `lf9ro`, `noXl`) keep the round-40 law;
  `SubsumptionDelay.spec41` is round 41. 164 + 163 theorems; `lake build` passes; axioms `propext`, `Quot.sound`. The
  replaced spec text: §10.19. No engine change.

Round 42 (user, 7 Dec, on round 41): "Let's revert the DM rule. We already have an SA rule for this purpose. The cases
which are not coverd by SA may lead to source/sink pair lose":

* DM1 reverted: the §6 law, its paragraph, ST12-ST12d, the LJ3 note and the open question §10.2 G2 are gone from the
  spec (text: §10.20). The case of O3 is the purpose of the SA rule (user); a cover of these rows outside SA can
  lose a source/sink pair (user). The location claims of the subsumption-invariant model (proof §R3) read
  a D must fact as a may claim of every source of its instance (K.2) and do not see such a loss; so the round-41 check
  "DM1 keeps the claims" held only inside that model (proof §R9).
* LF9 of round 41 stays.
* The subsumption-invariant witness C10 is DELAY-KIND again (round 2); K9 stays EQUAL (LF9).
* Lean: `AnyKindsOps`: `dMustCovers`, `dMustCoversRw`, `dropsCoveredRw`, `dropsCovered40` removed; `dropsCovered` is
  the round-40 cover again; `insertNew40` = the round-40 join with that cover. `AnyKindsOpsExamples`: `st12`,
  `insertNew_order_taint_must`, `dm1_rw_only_order_vector` removed. `SubsumptionDelay`: `spec42` (= `lf9ro`) replaces
  `spec41`, `spec41rw`. 164 + 160 theorems; `lake build` passes; axioms `propext`, `Quot.sound`. No engine change.

Round 43 (user, 7 Dec, on Q2 of `spec/any-kinds-implementation.md` rev 3: "Q2 a"; then "I don't known why we have such
LJ11. Let's investigate the origin"; then "Fix the spec"):

* Origin of LJ11. Round 40 applied Q-B to every cover site and added LJ11 for `DiagonalRelations.subtract`, a site that
  the LJ table did not list. Its NEW text copied the round-40 text of LJ1 and LJ3 ("an `ro` or `wo` leaf covers only the
  equal leaf of its own kind"): it read `subtract` as a cover of relations by relations of one store. The round-40 record
  says only "LJ11 added"; no user request, example or Lean definition stands behind the equal-leaf form.
* The code (VERIFIED): `subtract` has one caller, `compact` (`DiagonalRelations.kt:251`); `compact` is called from
  `FlowBackedSummaries.kt:63` with each FLOW row of `coveringFlows`. The covering tree is a FLOW row, the covered rows
  are TAINT diagonal rows of the same locations: the diagonal half of LJ4. The `tail` argument of `subtract` is the tail
  of the covered row; it selects equal leaves (STAR) or at-and-below (`[any]`), not a kind.
* The equal-leaf form contradicts LJ4 and Q-B: an `ro` FLOW row and a TAINT row at one leaf are two facts; the TAINT row
  can hold derivations that the FLOW row does not hold (a TAINT-only edge), and its removal makes the FLOW row claim
  `ro` for them (Z2). The Lean model already reads LJ11 as LJ4: `SubsumptionInvariant.lj4Covers` covers only with an
  `opens` FLOW row (`rw` or no kind), and its rule table lists "spec LJ4, LJ11" under `lj4`.
* LJ11 now: the site `DiagonalRelations.compact`; the rule of LJ4 (only an `rw` FLOW leaf, or a STAR leaf, removes TAINT
  diagonal rows; the FLOW row never changes; `subtract` does not change). No rule change for LJ1-LJ10, no Lean change.
  The implementation proposal (rev 3, LJ4-D) implements it. The replaced text: §10.21. No engine change.

## 4. Rejected and superseded options

### 4.1 The `req` design (round 1) and the §8.4 table before round 21

Blurb: kinds are relative to the premise instance (no requirement `req`, round 2); C2 gives every FLOW STAR start `∅`
(§4); the key rule reads the exclusion of the added fact. Round 1 = the `req` design.

| # | Code | Caller fact | Callee row | CURRENT | round 1 (`req`) | NEW | Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Q1 | `r1 = m1(a);` | added fact `a.[any-taint]/{g}` N at `x` | `x.*/∅ → ret.[ro-any]` D, `ret` from `x.f` (E12) | `r1.[any]` D | no D reply | `r1.[rw-any]` D (= CURRENT): `{g} ⊄ ∅` | `e12_target_tainted`, `e12_premise_not_inside`, `e12_no_produce` |
| Q2 | `r2 = m2(a);` | added fact `a.[any-taint]/{g}` N at `x` | `x.*/∅ → ret.[ro-any]` D, `ret` from `x.g` (E12) | `r2.[any]` D | `r2.[any]` D | `r2.[rw-any]` D | — |
| Q3 | `r = m2(a);` | added fact `a.[any-taint]/{g}` N above `x.f`, `f ∉ {g}` | `x.f.*/∅ → ret.[ro-any]` D (E13) | `r.[any]` D | no D reply | produced `r.[any-taint]/∅` N | `above_ignores_premise`, `key_sound_above` |
| Q5 | `y = w(x);` | caller STAR fact `x.*/{g}` N at `a` | `a.*/∅ → ret.[ro-any]` D, `ret` from `a.f` | `y.[any]` D | `y.[ro-any](firstOf{f})` | `y.[rw-any]` (CA2) | `c1_lost_precision` |
| Q6 | `y = w(x);` | caller STAR fact `x.*/{g}` N at `a` | `a.*/∅ → ret.[ro-any]` D, `ret` from `a.g` | `y.[any]` D | `y.[rw-any]` | `y.[rw-any]` | `c1_needs_cover` |
| Q7 | `r = m(a);` | added fact `a.[any-taint]/∅` N at `x` | `x.*/∅ → ret.[ro-any]` D | `r.[any]` D | no D reply | produced `r.[any-taint]/∅` N (K1) | `key_sound_at` |

Q1 and Q5 need a STAR start with the exclusion of the added fact; C2 gives `x.*/∅` (VERIFIED, §4), and a second start
`x.*/{g}` fails R0.count. Q1 and Q5 stay: Q-E1 (b) and U-K5 (b) (round 18), U-K8. Key-rule firings lost by Q1 are not measured (B7).

E12 before round 21 (with the round-1 column):

**E12. An added fact with an exclusion.** Callees `m1`, `m2`; the added fact `a.[any-taint]/{g}` at both calls.

| Statement | Fact before | CURRENT | round 1 | NEW | Ref |
| --- | --- | --- | --- | --- | --- |
| `y = x.f;` `// in m1` | `x.*/∅` N | row `x.* → ret.[any]` D | `ret.[ro-any](firstOf{f})` | row `x.* → ret.[ro-any]` D | TR1 |
| `y = x.g;` `// in m2` | `x.*/∅` N | row `x.* → ret.[any]` D | `ret.[ro-any](firstOf{g})` | row `x.* → ret.[ro-any]` D | TR1 |
| `y = x.f;` `// in m1` | `x.[any-taint]/{g}` N, the must start | row `x.[any-taint]/{g} → ret.[any-taint]/∅` N | same | same | — |
| `y = x.g;` `// in m2` | `x.[any-taint]/{g}` N, the must start | none: `g` is excluded | same | same | — |
| `r1 = m1(a);` | added fact `a.[any-taint]/{g}` N; the `m1` rows | `r1.[any-taint]/∅` N + `r1.[any]` D | N only | N + `r1.[rw-any]` D | K2, Q1 |
| `r2 = m2(a);` | added fact `a.[any-taint]/{g}` N; the `m2` rows | `r2.[any]` D | D | `r2.[rw-any]` D | K2, Q2 |

### 4.2 The drop form of the key rule

| rejected | the drop form (no fact): without a covering result it loses the target (`drop_form_uncovered`); it needed a flag (R3-4) |

### 4.3 Q-E1 (a): a STAR start for a MUST added fact (rejected, round 18)

Q-E1 (DECIDED (b), user, round 18: C2 as now). The rows after "decision" are the record of the rejected proposal (a)
(user, earlier: "it is not true that nothing changes in initial emission"):

| Item | Content |
| --- | --- |
| decision | (b): a MUST added fact keeps the must start at `[wo-any]` and `[rw-any]` entries, FLOW and TAINT; at an `[ro-any]` entry ES2d (TAINT, DECIDED) and ES1d (FLOW, PROPOSED) give the `$` start. The losses Q1 and Q5 stay (§8.4, U-K8); no slot `[ro-any]/excl` (U-K5 (b)). Examples: K12, the §9.1 rows with the must start of the added fact, §9.2 E5 |
| rule (rejected) | a MUST added fact `a.[any-taint]/excl` emits the STAR start `x.*/excl` (the start keeps the exclusion of the added fact), not the must start |
| scope (round 14) | FLOW `[wo-any]` and `[rw-any]` entries; at an `[ro-any]` entry ES1d (FLOW, PROPOSED) and ES2d (TAINT, DECIDED) give the `$` start instead. TAINT `[wo-any](markT)` and `[rw-any](markT)` entries: not stated, the must start stays (round 16) |
| starts | one start for one start; with `excl = ∅` it is the FLOW STAR start that other added facts already use, so the must start goes away |
| results | the added fact reads the rows of `x.*/excl`: a STAR row gives `[any-taint]/…` N (CURRENT, K12); an `[ro-any]` row gives `[any-taint]/∅` N (key rule); an `[rw-any]` or `[wo-any]` row gives the D reply |
| key rule | `actualExcl ⊆ premiseExcl` holds by construction, so the losses Q1 and Q5 (§8.4) go away (U-K8) |
| gap | equal to the must start only if `[ro-any]` keeps an exclusion: at `y.g = c;` the must-start fact `y.[any-taint]/∅` N gives `y.[any-taint]/{g}` N, the STAR-start fact `y.[ro-any]` gives `y.[rw-any]` (TR7). Needs the slot `[ro-any]/excl` (U-K5) |

### 4.4 U-K9' (b): the analysis kinds as engine kinds (rejected, round 18)

The analysis kinds (`stepCovered` in the Lean model) are the round-2 kinds: `rw` wherever the must start can lose the
covering result. They are below the NEW kinds (`covered_step_le`, `covered_run_le`). With them as the engine kinds and a
condition "the added fact is at or above the entry", every produced fact would be subsumed: option U-K9' (b), rejected in round 18.

### 4.5 NZ1 options before U-K15

* Round 8, option (a): the re-key gives `[rw-any]` (`wo_inst_widen_vector`): the instance widens from `Root` to
  `Inst(∅)`. It lost the true `wo` of NZE4.
* Round 19, option (c) (commit 7fbe5b684, NC1-NC5): kinds in a FLOW `$` start taken on `Inst(∅)` at the cut. Round 20
  replaced it by LX (U-K15).
* U-K16, round 8: options (a) `rw` reads and (c) keep the widening were withdrawn in round 10.

The LX block of round 20, with the round-8 column:

#### NZ1 keeps the kind; `wo` turns into `rw` where an exclusion is lost (LX; user, round 20)

User, round 20: "If we have x.$ -- ret.f.[wo-any], this means that the analyzed code simply prepend a bunch of fields
before the x object. Thus, when we turn into x.* we are remain correct with wo-any. The key is the summary application
point: we should work similar to C2 -- turn wo into rw at the caller side, if we lose the exclusion".

```
NZ1(x.$ → leaf.[kind]) := x.*/∅ → leaf.[kind]                         -- DECIDED (user, round 20): the kind is kept
LX: in a FLOW $ start, where a $/E fact gives an [any] result, the result is wo only if no exclusion is lost,
    as for the STAR fact */E of the re-keyed start x.*/∅:       -- DECIDED at a call (user); PROPOSED at a cut (U-K23)
      the cut (CT6, CT8)          E = ∅                                (CT1; else CT2: rw)
      a call at src (CA15)        E = ∅ and rowExcl = ∅                (into_at)
      a call below src (CA16)     E = ∅ and first ∉ rowExcl            (into_below)
    otherwise rw (CT6x, CT8x, CA19)        -- as C2: a start drops the caller exclusion and callKind gives rw (W8, CA2)
-- a TAINT $ start (ES2: x.p.$(markT)) is not re-keyed (premise.isFlow = mark *, Premise.kt:19): CT6, exact_into on Root
```

| # | Code | Fact before | `$` start | Result: round-8 (a) | Result: NEW (LX) | Stored row after NZ1: (a) / NEW |
| --- | --- | --- | --- | --- | --- | --- |
| LX1 | `ret.f = c;` `// field limit 1` | `c.g.$/∅` N | `x.$`, FLOW | `ret.f.[wo-any]` D (CT6) | same | `x.*/∅ → ret.f.[rw-any]` D / `x.*/∅ → ret.f.[wo-any]` D |
| LX2 | `ret.f = c;` `// field limit 1` | `c.g.$/{h}` N | `x.$`, FLOW | `ret.f.[wo-any]` D (CT6) | `ret.f.[rw-any]` D (CT6x) | `x.*/∅ → ret.f.[rw-any]` D / same |
| LX3 | `ret = w(c);` | `c.$/∅` N at `a`; row `a.*/∅ → ret.f.[wo-any]` D | `x.$`, FLOW | `ret.f.[wo-any]` D (CA15) | same | `x.*/∅ → ret.f.[rw-any]` D / `x.*/∅ → ret.f.[wo-any]` D |
| LX4 | `ret = w(c);` | `c.$/{h}` N at `a`; row as LX3 | `x.$`, FLOW | `ret.f.[wo-any]` D (CA15) | `ret.f.[rw-any]` D (CA19) | `x.*/∅ → ret.f.[rw-any]` D / same |
| LX5 | `ret = w(c);` | `c.$/∅` N at `a`; row `a.*/{g} → ret.f.[wo-any]` D | `x.$`, FLOW | `ret.f.[wo-any]` D (`exact_into`) | `ret.f.[rw-any]` D (`rowExcl ≠ ∅`) | `x.*/∅ → ret.f.[rw-any]` D / same |
| LX6 | `ret.f = c;` `// field limit 1` | `c.g.$(markT)/{h}` | `x.$(markT)`, TAINT | `ret.f.[wo-any](markT)` D (as CT6, `Root`) | same | no re-key: `x.$(markT) → ret.f.[wo-any](markT)` D |

| # | Item | Content |
| --- | --- | --- |
| LX-S1 | soundness | the user's reading: the rows of `x.$` follow the object `x`, so its subtree moves with it; a write below adds the field to E (alias writes as in a STAR start, NZE3). A `wo` with `E = ∅` holds on `Inst(∅)` (LX1, LX3: `cut_star_wo`, `call_wo`); a lost exclusion gives `rw` (`cut_star_exclusion_not_wo`), as for a STAR start |
| LX-S2 | effect | NZE4 `wo` (true), NZE5 `rw`; no result change: only ES3 reads `wo` (pair kinds), so NEW drops more companions than (a) |
| LX-C1 | Notation, K.2 | no change: a `$` fact still claims the premise root; LX only makes `wo` stricter |
| LX-C2 | where the exclusion is lost (U-K23) | in NZE5 the write `x.h = w;` and the cut are inside `m`; the caller of `m` sees only the stored row `x.*/∅ → ret.f.[wo-any]` D, so it cannot turn `wo` into `rw`. LX therefore acts where the exclusion is lost: at the cut (CT6x, CT8x: new PROPOSED rows in §1; CT6, CT8 unchanged) and at a summary application (CA19) |
| LX-C3 | U-K22 | for a FLOW `$` start LX replaces `exact_into` (CA15, CA16 keep `wo`, by `into_at`, `into_below`); `exact_into` stays for a TAINT `$` start |

### 4.6 Other removed text

* K.5 (dropped in round 17): its rules NK1 ("no kind: the C2 entry index, …") and the `wo` reader row are in §8.2 and
  PD7.
* §4, round 11 to 17:

Status (user, round 11): Notation, Kinds and §1-§3 are VERIFIED; this spec does not change them. A rule from §4 on that
needs a change there names it as a conflict for the user. Round 17 (user): the fixes of §12.2 are applied there, and
K.5 is dropped: its rules are in §7.3 (PD7) and §8.2.

* §4.2, round 13:

Correction (round 13): the round-12 block gave `x.p.$(boundMark)` to every added fact at `x.p` or above it. CURRENT `emit`
gives a start above an entry only to an `[any]` or must added fact whose tail admits the rest of `p`
(`RestrictedInitialPolicy.kt:53`), and ES2 adds no start. The block now names the start of a TAINT STAR entry
(`:37` at, `:60` above): the same start in every cell ES2a-ES2e, so no cell changes.

### 4.7 P-K5: refine a restricted row by the pair kind (not adopted, U-K14 (a), round 23)

The exit kind is `reverse(pair kind)` (§7.3): a claim of the consumer flows from the entry region to the exit. It could
refine the kind of the restricted row only where the row and the pair are about the same flows (P-K5, PROPOSED, U-K14):

```
refine(rowKind, pairKind) := reverse(pairKind)  if rowKind = rw and R1-R4 and A2 hold
                             rowKind            otherwise                                     -- refine_sound
```

| # | Condition of P-K5 | Content | Vector if it fails |
| --- | --- | --- | --- |
| R1 | premise | the row premise is the start that C2 gave at the entry path from an added fact at the entry (§4, "at"): `entryPath.*/∅`; its instance is `region(entry)` | `refine_start_below_not_ro` (a start below the entry) |
| R2 | region | the restricted conclusion is at the exit path (at the exit, or moved there from above) and the exit instance is whole (`exitPath.[any]` or `exitPath.*/∅`); below the exit only `ro` survives (`ro_narrow`) | `ro_region_widen_vector` (an exit `*/exitExcl`), `refine_below_exit_not_wo` |
| R3 | pair | the pair of this restriction: one method, block scope and exit port (`ScopedSummaryKey.reversed()`, `BlockHandOff.kt:33`) | — |
| R4 | marks | the row and the entry have the same mark slot (FLOW `*`, or one concrete mark) | `empty_conn_rw` (a mark with no flow) |
| A2 | derivations | every derivation of the consumer row is a derivation of the producer row. NOT GUARANTEED: F and B make N or D facts at different places, and an N store keeps only the covering fact (N2b), so a producer row can miss a derivation of the consumer row (RF1) | `refine_other_derivation_vector` |

### 4.8 SC': one abstract carry pair per static slot (rejected, round 25)

Blurb: the first round-25 design of the run-1 → run-2 static carry. It gave every static slot one pair, entry
`S.p.[any](*)`, exit `S.p.*(*)/∅`, and C2 and C5 both read it (proto/flow-carry-20261204 c518feff4, `protoCarry=flow2`).
The kept design SC1 changes only the mark of the C2 carry (spec §7.4).

| # | Static fact (run 2) | CURRENT start | SC' start | SC1 start |
| --- | --- | --- | --- | --- |
| 1 | `S.p.[any](markT)` | `S.p.*(markT)/∅` D, twin `S.p.*/∅` N | `S.p.*/∅` N | `S.p.*/∅` N |
| 2 | `S.p.$` (FLOW) | `S.p.$` | `S.p.*/∅` N | `S.p.$` (CURRENT) |
| 3 | C5 of a start at `S.p` | the identity carry of the start | the slot pair: the conclusions below and above `S.p` are kept | the identity carry (CURRENT) |

Results were equal (Stirling to run 5, OWASP, Conductor, the jvm and rule suites; dataflow: the 32 of SC1 and
`DemandRelativeRestrictionTest`). Rejected because Stirling backward run 6 timed out in 2 of 2 launches (CURRENT 3-5 s):
about 650,000 C2 queries at `GeneralUtils#saveKeyToSettings` and about 140,000 at each
`ApplicationProperties$Security$OAUTH2` setter (the static configuration objects of the Spring bean registry). Run 4
already analyzed 427 methods (CURRENT 95) with 16,395 demand edges (CURRENT 4,587). INFERENCE: row 2 and row 3 widen
every FLOW `$` static start to the whole slot, so each configuration setter that writes the slot becomes a start.

### 4.9 SC4: a carry-local restriction for U-K25 (not needed, round 28)

Blurb: the round-28 answer to the user's U-K25 words, made before the code read. It acted only at C5 route 3 of run 2
(the carry), so no rule of a later run changed. The code read then showed that the carry exit is already STAR (spec
SC-C3): NZ4 has no input there, and SC4 is not needed.

```
SC4 (NEW, run 2): the carry restriction of a FLOW $ start S.p.$ uses the exit S.p.*/∅ and keeps no leaf strictly below S.p
```

| Conclusion of the carry start | Round 27: the assumed exit `S.p.$` | SC4 |
| --- | --- | --- |
| `[any]` at `S.p` | `S.p.$` D (NZ3f), then `S.p.*/∅` D (NZ4) | `S.p.[kind]` D |
| `[any]` above `S.p` | `S.p.$` D, then NZ4 | `S.p.[ro-any]` for `ro`, else `S.p.[rw-any]` |
| a leaf below `S.p` | none | none |
| `$`, `*` | CURRENT | CURRENT |

The code restricts at `S.p.*/∅` and keeps the rows below the slot: that is CURRENT (SC-C3), not an added row.

## 5. Prototype `proto/ro-any-20261201`

Prototype defects (spec §8.6 before round 21):

| Item | Code (`proto/ro-any-20261201`, VERIFIED) | Data (MEASURED) | Status in NEW | PROVED |
| --- | --- | --- | --- | --- |
| V1 store split | `Groups.kt:28,40`: the group key has `ro`; `Groups.kt:186-189` `anyCovers`: plain never covers ro | Stirling-PDF b11: +117 rows, +85 kept rows | closed: one row per position, conservative join (§6) | `insert_forget`, `insert_count`; vectors `proto_store_grows`, `proto_store_order_dependent` |
| V2 extra MUST facts | `EdgeApplication.kt:64` (`roEdge`); `:101-102`, `:147`: the produce form with no instance condition | fires in run 1 (582 times on OWASP); Conductor run 7 ×3.3, b7 rows +16 %, b6 +14 %, 47,143 key N results | partly closed: run 1 (out of scope), an added fact below the STAR premise (K5) and an excluded first accessor (K4) do not fire; the rest is DV-N (U-K9') | `instance_covers_sound`, `e12_no_produce`, `excluded_first_no_produce`; vector `key_rule_layer_change` |

The split of the Conductor cost between V1, the V2 makers now closed, and DV-N is not measured (B4, B9); the attribution
to V2 is INFERENCE.

DV-N, the measured row (spec §8.5 before round 21):

| measured | prototype step 1 = the produce form without the instance condition (it also fired in run 1 and below the STAR premise) and with the V1 store split: Conductor run 7 ×3.3 (23 s → 1 m 16 s), b7 rows +16 %; OWASP ends at run 7, SARIF equal, 50 routes lost; the split between V1, the closed V2 makers and DV-N is not measured (B4, B9) |

Project examples that the kinds do not change (spec §9.2 before round 21):

**E7. Stirling-PDF R_s / R_d at `EmlParser$EmailAttachment#getFilename()`** (offered `<this>.filename.MUST/xss`).

| Row | CURRENT | NEW (N0) | N2 |
| --- | --- | --- | --- |
| R_s `<this>.filename.*/FLOW → ret.*` | STAR N | same (no `[any]`) | same |
| R_d `<this>.filename.MUST/FLOW → ret.{[], Matcher#group, Matcher#input, String#bytes}.MUST` | must record N | same; its B view is `wo` (RV1) | 4 rows `<this>.filename.* → ret.X.[ro-any]`, D |
| cover R_s over R_d | per leaf at the result; replay order matters | same | none at the record level: different layers (`O1FlowStar.star_not_cover_may`) |
| launch-dependent replay order | yes | yes | yes |

The kinds do not change F1-Stirling (§2.12 of `next-iteration-l1-f1-o1.md`).

**E10. Conductor `replace ↔ replaceList` (L1).**

| Item | CURRENT | NEW |
| --- | --- | --- |
| loop rows over `Object` values | `[any]` D, breadth in plain rows | `rw`: not `ro` (census) |
| key-rule sites, run 7 | — | 1,281 of 24,084 D applications (prototype, MEASURED) |
| new MUST facts | — | prototype (with V1, no instance condition): b7 +16 %, run 7 23 s → 1 m 16 s; NEW: DV-N facts and the must starts after them (unknown, B4) |
| run-8 timeout (breadth) | yes | yes |

## 6. CL10: the CURRENT gap

The CL10 label before round 21:

| FIX of a CURRENT gap (user, 2 Dec): the catch-all `else c.copy(demand = true)` (f2c7392f6, 16 Oct) predates concrete-mark STAR facts (W2 banned them; f5093d6a0, 31 Oct, added them and kept "the current partial-cleaning approximation", run1-correlated-concrete-initials.md §4.1); DV5 (`taint_clean_kept_ro`; `kill_not_ro`, `kill_not_wo`) |

## 7. Review of the VERIFIED part (round 16; applied in round 17)

Blurb: user, round 16: "revisit all section before the 4 for the remaining gaps". Notation, Kinds and §1-§3 are VERIFIED
(round 11), so this spec did not edit them; each row gives a proposed fix for the user (U-K21). Round 17 (user, U-K21 DECIDED): the
column "Round 17" gives what was done. Most rows are stale
because of ES2 and ES3 (DECIDED after round 11). VG13 and VG14 are new questions. The parts that are not verified are
already consistent: §5.1 NZ4, NZE6 and §8.2 were changed in round 16.

| # | Place (VERIFIED) | Text now | Gap | Proposed fix | Class | Round 17 |
| --- | --- | --- | --- | --- | --- | --- |
| VG1 | status line | "review round 9", "142 theorems" | the spec is at round 16; `AnyKinds.lean` has 146 theorems (last Lean change: round 11, a5085ab1e) | "review round 16, 3 Dec 2026", "146 theorems", after a new `lake build` | stale | APPLIED |
| VG2 | "In short" (intro); §2 blurb; §2.3 blurb | "one NEW rule (the key rule, §2.3)"; "the only NEW rule" | ES2 and ES3 (DECIDED) are NEW C2 rules: they read the entry kind and give fewer starts; ES1 (PROPOSED) would be a third | intro: "NEW rules: the key rule (§2.3) replaces one D reply by one N fact; ES2 and ES3 (§4) give fewer starts at `[ro-any](markT)` and `[wo-any]` entries"; §2, §2.3: "the only NEW rule of summary application" | stale (ES2, ES3) | APPLIED |
| VG3 | Notation `pair kind`; K.3, last paragraph | "the consumer reads `reverse(pair kind)`" | C2 in the consumer reads the joined pair kind as written (`entryKind`, the producer claim). The claim is the same; only the reader differs | add: "C2 reads it as written: `entryKind` (§4, PD5)" | wording (ES2, ES3) | APPLIED (Notation `pair kind`, K.3) |
| VG4 | Notation `must start of the added fact` | "the CURRENT must start `entryPath.[any-taint]/excl` that C2 emits for a must added fact at or above the entry (§4); no rule reads it" | (1) at an `[ro-any](markT)` entry ES2 gives `x.p.$(markT)` and no must start; ES1 and Q-E1 (PROPOSED) would replace it too. (2) `excl` is the exclusion of the added fact at the entry path (`RestrictedInitialPolicy.kt:35`) and the exclusion of the entry above it (`:57`). (3) Only an `[any]` entry gives it; a STAR or `$` entry gives `x.p.$` (`:37`, `:60`) | state (1)-(3) | stale (ES2); incomplete | DROPPED: the Notation row is removed (user: "do we really need this notation?"); "the must start of the added fact" in §9 and B1 reads as plain words; the `start` row defines a must start |
| VG5 | K.5 NK1 | "No kind: the C2 entry index, …"; "C2 and the restriction read `forget` of a pattern" | conflicts with ES2 and ES3 (DECIDED): C2 reads `entryKind` | after U-K19: "C2 reads `forget` of the added fact and `entryKind` of an `[any]` entry (§4); the restriction reads `forget`" | conflict (ESD2, U-K19) | K.5 DROPPED (user: "All the rules are defined and explained in the later sections"): the NK1 list is PD7; the C2 index is U-K19 |
| VG6 | K.5, row "`wo` read" | "No rule reads `wo` or a reversed `ro` yet" | ES3 reads the pair kind `wo`; ES2 reads the pair kind `ro` as written | "C2 reads the pair kinds `ro` (ES2) and `wo` (ES3); no rule reads a row `wo` or a reversed `ro`" | stale (ES2, ES3) | K.5 DROPPED: carriers, readers and `wo` are in §8.2 |
| VG7 | K.2, DS1, column "Code example" | "the callee demand `x.[any](markT)`: start `x.*(markT)` D (and its FLOW form `x.*` N …)" | holds only at `x.[wo-any](markT)` and `x.[rw-any](markT)`; at `x.[ro-any](markT)` ES2 gives `x.$(markT)` D (an `[any]` added fact at a `$` start: the loss case, `AdmittedInitial.kt:28-29`) | write `x.[rw-any](markT)` | stale (ES2) | APPLIED |
| VG8 | K.2, DS15, column "Code example" | "the TAINT entry `a.[ro-any](markT)` … the FLOW companion row `a.*/∅ → ret.[rw-any]` D" | does not occur after ES2: an `[ro-any](markT)` entry gives no STAR start, so no FLOW form `a.*/∅` N. NZ4 stays at `[wo-any](markT)` and `[rw-any](markT)` entries (§5.1, changed). "Companion" here is the FLOW form, not the `$` companion of §4 | `a.[rw-any](markT)`; "the FLOW-form row" | stale (ES2); term | APPLIED |
| VG9 | K.2, DS2, column "Code example" | "the added fact `a.*/∅` N at the demand entry `x.[any]`: start `x.*/∅` N" | if ES1 lands, the start at `x.[ro-any]` is `x.$` N | only if U-K17 (a): write `x.[rw-any]` | stale if ES1 lands | APPLIED: `x.[rw-any]` holds with or without ES1 |
| VG10 | K.2, row `y.[any-taint]` D | "MD1-MD6" | the MD table has MD7 (GROUP mode); K7 says MD1-MD7 | "MD1-MD7" | typo | APPLIED |
| VG11 | §1.1 TR3; §1.2 BR7 | TR3 NEW `y.[ro-any]`; BR7 OLD `x.[any]` D, NEW `x.[ro-any]` | the input is TAINT, so the result has the mark | `y.[ro-any](markT)`; `x.[any](markT)` D, `x.[ro-any](markT)` | typo | APPLIED |
| VG12 | §2.3 K1, K2, K7, K8, K9, K11 | the row of the STAR start `x.*/∅` at the entry path; the cells do not give the origin of that start | a must added fact at an `[any]` entry gets the must start (`:35`), not `x.*/∅`. The STAR start comes from a STAR or `[any]` added fact at another call (`:32`, `:34`), as K3 and K5 say. With only the must added fact, the callee has only the must start (K12) | name the start as K3 does: "start `x.*/∅` exists (a STAR or `[any]` added fact at another call)" | incomplete | WITHDRAWN (user: "I see valid row (summary edge) and valid caller fact"): a callee is given by its rows ("How to read"), so the row is a given; K3 and K5 name the other start only as a note |
| VG13 | §2.1 `callKind` | no case for a `$` added fact: `rw` by "otherwise" | in a restricted run a `$` added fact reads a STAR row by `overlap` (`satisfies` `Reference.kt:197-198`). For a `$` added fact of a `$` start (instance `Root`) at or below `src` and a `wo` row, `wo` holds on `Root`: the root object lands in the region (as CT6, `exact_start_wo`). So `rw` is not the maximal sound kind ("How to read the example tables"). ES1 and ES2 make more `$` starts. No result changes: only ES3 reads `wo`, on pair kinds, and a lost `wo` keeps the companion (sound) | (a) a `callKind` case `exact_into`: `a.$` in a `$` start, at or below `src`, `rowKind = wo` → `wo`, with a Lean theorem; (b) record it as a known loss | precision; INFERENCE | PROPOSED: §2.1 `exact_into`, CA15-CA18; PROVED `exact_into`, `exact_call_wo`; VECTOR `exact_star_call_not_wo`, `exact_call_not_ro`; U-K22 |
| VG14 | K.4 | re-delivery covers row kinds; the entry kind is not named | C2 reads `entryKind`. If a pair can join during a consumer run, a change `ro → rw` or `wo → rw` must re-run C2 for the added facts already admitted; by EM1 this only adds starts. INFERENCE, not traced: the hand-off makes the pairs before the consumer run (§7.3), so `entryKind` is fixed in the run | check the code; then state it in K.4 or §7.3 | incomplete; INFERENCE | PROPOSED text in K.4 with VERIFIED code facts (`HandOff.kt:77,120,201`, `DemandStore.kt:502-559`); VK1-VK4; U-K19 (a) now VERIFIED |
| VG15 | Notation | no rows for the §4 terms | `entryKind`, `covers`, EM1, "companion" (the `x.p.$` N start below an `[any]` entry, `:80-84`) and "FLOW form" (the `*` N start for each concrete-mark STAR start, `:77-79`) are not defined there; DS15 uses "companion" for a FLOW form (VG8) | add the rows | readability | APPLIED: `entryKind`, companion, FLOW form, `covers`/EM1 |

Checked, no gap: `premiseExcl = ∅` for every FLOW STAR start of a restricted run (Notation): `emit` normalizes the entry
first (`RestrictedInitialPolicy.kt:17`, `normalizeDemandFieldExclusion` `Reference.kt:148-151`), the run-2 STAR start
below a STAR entry included (`:43`). §2.1 "a STAR added fact reads only callee premises at or above it": `satisfies`
`Reference.kt:190-191`. Position terms, K.1, K.3 formulas, the K.4 lattice and the §3 rule rows: no change needed.

## 8. Id map (round 4 → round 5)

| Round 4 | Round 5 |
| --- | --- |
| §2.5 P1 F / B | TR1 / BR1 (§1) |
| P2 | CL11 (§3.3) |
| P3 | TR3 (TAINT restricted, `ro`), TR3c (FLOW restricted, `ro`), TR3a' (run 1, `rw`) (§1) |
| P3w | TR3a, TR3a' (§1) |
| P4 | TR11 (§3.2) |
| P5 | SR2 (§3.1) |
| P6 | CL12 (§3.3) |
| PG1 F / B | TR6, TR7 / BR4, BR6 |
| PG2 F / B | TR6 / BR4 |
| PG3 F / B | TR4, TR5 / BR5 |
| PG4 | TR10 (§3.2) |
| PG5 | CA1 (§2.1) |
| PG6 | TR14 (§1) |
| LD1 F / B | §2.2: CA14; FLOW: does not occur / BR8 |
| X1 F / B | CT1 / CT8 |
| X2 F / B | CT2 / CT9 |
| X3 F / B | CT3-CT5 / CT10 |
| X4 F / B | CT6, CT6', CT7 / CT8 |
| CS1, CS2, CS3, CS4 | CL4, CL3, CL6 and CL7, CL14 |
| RV1-RV3 | RV1-RV3 (§2.4) |
| RV4 | BR8, BR9 (§3.2) |
| S1, S2, S3 | S1 (§4), S2 (§2.5), S3 (§3.1) |
| S4, NK1 | K.5 (round 17: §8.2, PD7) |
| W1 | TR3a, DS4 |
| W2 | CL13, DS5 |
| W3 | §4 row W3, DS3 |
| W4 | CL10, DS6 |
| W5 | TR7, CL3 |
| W6, W7 | §5 |
| W8 | §4 row W8 |
| W9 | removed: the creation sites are the rows |
| W10 | removed: a reversed conjunction gives `$` or `[any]` (DS10, CO2) |
| TR3 (round 4: `ro`) | TR3 (`ro` in later runs, U-K11 (b)), TR3a' (run 1) |
| TR3b, TR3b' | CL10, TR3 |
| TR12, TR13 | CL11, CL12 |
| BR7 (round 4: `ro`) | BR7 (later runs, `ro`), BR7a (run 1, `rw`), BR7c |
| CA14 (round 4: `ro` with `/∅`) | CA14 (later runs as round 4; run 1 `rw`) |
| §2.6, §2.7 | K.2 (DS table), K.5 (round 17: §8.2) |
| §3 Q1-Q7 | §8.4 |
| §6 | §4 |
| §7 ST1-ST9 | §6 |
| §8 | §5 |
| §9 K1-K13 | §2.3 |
| §10 CT1-CT8 | §1 CT1-CT10 |
| §11 CL1-CL9 | §3.3 CL1-CL14 |
| §12 H1 | §5 |
| §12 H2-H7, H9 | §7.2 |
| §12 H8 | §7.1 HS1-HS3 |
| §13-§15, §19, §20 | §8 |
| §16 | removed: each exclusion rule is in its table (§1, §2.1, §2.3, §4, §5) |
| §17, §18 | §9 |
| §21, §22, §23 | §10, §11, §12 |
| new | DS1-DS16 (K.2), SR1, SK1, CO1, CO2 (§3.1), TR15 (§3.2), CT9, CT10 (§1.2), HS1-HS4 (§7.1), B10-B12 |

## 9. Open-question examples of rounds 21-22 (answered or rewritten later)

#### U-K23. A cut of a `$/E` fact in a FLOW `$` start (CT6x, CT8x)

```
m(x):                // the FLOW $ start x.$ (the C2 companion)
  x.h = w;           // x.$/{h} N
  c.g = x;           // c.g.$/{h} N
  ret.f = c;         // field limit 1: c.g.$/{h} is cut to ret.f.[any] D; the cut drops {h}
k(p):
  y = m(p);          // p.*/∅ N reads the stored row of m (CA7)
```

Values: `p = o1`, `o1.h = v1` → `y.f = o3`, `o3.g = o1`, `o1.h = w`: the start value `v1` of `p.h` is at no location.

| Option | Row of `m` after NZ1 | Fact at `k` | For | Against |
| --- | --- | --- | --- | --- |
| (a) CT6x, CT8x: the cut of a `$/E` fact, `E ≠ ∅`, gives `rw` | `x.*/∅ → ret.f.[rw-any]` D | `y.f.[rw-any]` | sound; the cut is the only place that sees `{h}` (LX-S3) | one more case in §1 (VERIFIED): the cut reads `E` of a `$` fact |
| (b) CT6 `wo` for every `$/E` | `x.*/∅ → ret.f.[wo-any]` D | `y.f.[wo-any]`: false | no change in §1 | a false `wo`; ES3 reads it as a pair kind |

Preferred: (a): NZE5, LX2; NZE4 and LX1 stay `wo`.

#### U-K22. A `$` caller fact of a TAINT `$` start (§2.1)

```
m(x):                // the TAINT $ start x.$(markT) (ES2 at an x.[ro-any](markT) entry); NZ1 does not re-key it
  c = x;             // c.$(markT)
  ret = w(c);        // w: row a.*(markT)/∅ → ret.f.[wo-any](markT) D (a cut, CT1)
```

| Option | Fact after `ret = w(c);` | For | Against |
| --- | --- | --- | --- |
| (a) `exact_into`: `wo` at `src`, or below it with an admitted first accessor | `ret.f.[wo-any](markT)` D: the root of `x` lands below `ret.f` (`exact_call_wo`) | exact on `Root`, the instance of a TAINT `$` start; the same claim as CT6 at a cut (LX6) | one more `callKind` case |
| (b) `rw` for every such fact | `ret.f.[rw-any](markT)` D | no new case | a true `wo` is lost: ES3 keeps a companion at the entry that this row makes |

Preferred: (a): CT6, LX6.

#### U-K17. A `$` start at a FLOW `[ro-any]` entry (ES1, §4.1)

```
m(x):  ret = x.f;    // F row x.*/∅ → ret.[ro-any] D; the B pair (ret.[ro-any], x.*/∅)
k(a):  r = m(a);     // B consumer run; the added fact r.*/∅ N at the entry ret
```

CURRENT start `ret.*/∅` N gives the row `ret.*/∅ → x.f.*/∅` N (BR3). The ES1 start `ret.$` N gives `ret.$ → x.f.$`, which
NZ1 re-keys to the same row (ESE1). The counter-case ESE5: the `ro` leaf comes through a must record of `w` that keeps
only the path `ret = x;` (N2b), while `w` also has the path `ret = x; ret.g = x.h;`. There the `$` start serves
`a·rest → r·rest` only and misses `a.h → r.g` (ES-S5, INFERENCE, B23).

| Option | For | Against |
| --- | --- | --- |
| (a) adopt ES1a-ES1g; `entryKind` in the C2 index (U-K19); a gate before it lands (ESD3) | fewer consumer facts (no reads below the start); the same rows on ESE1, ESE2 | ESE5 loses a flow, the same gap as at a STAR entry |
| (b) as (a), but keep the CURRENT starts below the entry (ES1f CURRENT) | the starts below the entry stay | a smaller gain; ESE5 stays |
| (d) do not adopt | no flow is lost | no gain |

Preferred: (d): ESE5; (a) if B23 shows that ESE5 does not occur.

#### U-K19. `entryKind` in the C2 entry index (PD5)

```
m(x):  two pairs with the entry pattern x.[any]: (x.[wo-any], ret.*/∅) and (x.[ro-any], z.*/∅)
k(a):  r = m(a);     // F consumer run; the added fact a.f.*/∅ N, below the entry
```

C2 must read the kind of the pattern, not of one pair: `entryKind = wo ⊔ ro = rw`, so C2 keeps the companion and gives
`x.f.*/∅` N and `x.$` N (ES3E3). With the `wo` pair only it gives `x.f.*/∅` N (ES3a).

| Option | For | Against |
| --- | --- | --- |
| (a) the C2 entry index keeps `entryKind`, a payload outside the key, joined as pairs are added (as PD1) | ES2 and ES3 (DECIDED) need it; the store of a run is frozen before the run (K.4), so C2 needs no re-emission | a payload in the index |
| (b) another site, e.g. C2 joins the pair kinds of the pattern at emission (`byEntry`, PD6; not checked) | no index change | a join for each added fact |

Preferred: (a): ES2a-ES2f, ES3a-ES3c, ES3E3 and VK1-VK4 read `entryKind` per entry pattern.

#### U-K3. Must-record normalization (§8.6)

```
w(x):                // F; the must start x.[any-taint]/∅ N
  ret = x;           // ret.[any-taint]/∅ N
  ret.g = c;         // ret.[any-taint]/{g} N; R1 saves the record x.[any-taint]/∅ → ret.[any-taint]/{g} N
```

| Option | The record after the option | For | Against |
| --- | --- | --- | --- |
| (a) N0: no change; `mustRec_iff_ro` is the meaning of the record | `x.[any-taint]/∅ → ret.[any-taint]/{g}` N, saved by R1, not handed off; its B view `ret.*/∅ → x.[wo-any]` D (RV1) | exact; R0 holds; a saved record result covers a produced fact (`subsumes`) | none |
| (b) N2: store a FLOW must record as `x.*/∅ → ret.[ro-any]` | `x.*/∅ → ret.[rw-any]` D (TR7: `{g}` has no slot) | one row form for FLOW | N → D (N2a); a join loses the `ro` derivation (N2b); extra facts (N2c); new demand rows (N2d); R1 does not save it (N2e) |

Preferred: (a): RV1, RV2, K12.

#### U-K7. The kind of a start fact (S1)

```
v = C.f;             // run 1; another method wrote a source value to C.f: static.C.f.[any-taint](markT)
                     // the run-1 mark request gives the start static.C.f.[any](markT) D, its own premise
```

The start fact is the identity of its premise: `ro` and `wo` both hold (`start_identity`).

| Option | Stored kind | For | Against |
| --- | --- | --- | --- |
| (a) store `ro` | `static.C.f.[ro-any](markT)` D | no new kind; no rule reads the `wo` of a row (§8.2) | the `wo` half is lost: reversed, the row is `wo` only |
| (b) a fourth kind `id` below `ro` and `wo` | `static.C.f.[id-any](markT)` D | exact | a new lattice element in every table and in the Lean model, with no reader |

Preferred: (a): S1, S3 store the identity as `[ro-any]`.

#### U-K14. Does the pair kind refine a restricted row (P-K5, §5)?

```
w(x):  path 1: ret = x;        path 2: ret = x; ret.g = c;
       // the row x.*/∅ → ret.[rw-any] D (path 1 ro, path 2 rw: TR7); the must store keeps the path-1 record only (N2b)
m(a):  r = w(a); return r;
       // B run of m: through the view of the path-1 record, ret.*/∅ → a.[wo-any] D; the pair (a.[wo-any], ret.*/∅), kind wo
       // F run of m (the consumer): a.*/∅ → ret.[rw-any] D, restricted at the exit ret.*/∅ (RF1)
```

| Option | Restricted row | For | Against |
| --- | --- | --- | --- |
| (a) keep the row kind | `a.*/∅ → ret.[rw-any]` D: sound | the restriction reads no kind (R0) | no refinement where it would hold |
| (b) P-K5: `rw` → `reverse(pairKind)` under R1-R4 and A2 | `a.*/∅ → ret.[ro-any]` D: false on path 2 (`ret.g` holds `c`); the key rule would produce a false N must fact | more `ro` rows where A2 holds | needs A2, which RF1 breaks; a proto-branch check first (B19) |

Preferred: (a): RF1, K9, NZE5.

#### U-K16. The NZ4 shape (§5.1)

```
m(x):                // the FLOW form x.*/∅ N of a TAINT STAR start at an x.[rw-any](markT) entry
  ret = x.f;         // ret.[ro-any] (TR1)
  ret.g = w;         // ret.[rw-any] (TR7); at the exit ret.$(markT): x.*/∅ → ret.$ D (NZ3f)
k(p):
  r = m(p);
  y = r.g;
```

| Option | Row of `m` | `y` at `k` | For | Against |
| --- | --- | --- | --- | --- |
| (a) keep the FLOW `$` D conclusion after a restriction (no `$` → `*`), as for TAINT (NZE8) | `x.*/∅ → ret.$` D | `r.[any]` D (LD1), so `y.[rw-any]`: sound | meets NZ-R1; TR3c and BR7c stay `ro`; no false must fact | a new shape in the store (a FLOW `$` D conclusion); the C2 difference at the next call (NZE6c, B21) |
| (b) keep CURRENT NZ4 | `x.*/∅ → ret.*/∅` D | `r.*/∅` D, so `y.[ro-any]` (TR3c): false, `y = w` has no source in `p` | no shape change | a D STAR fact made by a widening; K1 at a caller of `k` can produce a false N must fact (NZE6a, `nz4_read_not_ro`) |

Preferred: (a): NZE6a, NZE8; NZ4 meets no identity `$`, because NZ1 runs first (INFERENCE).

#### U-K14. Does the pair kind refine a restricted row (P-K5, §5)?

The pair kind is a claim of the producer run. P-K5 would use it to turn an `rw` row of the consumer run into `ro`. In
this example the producer saw only the run of `w` without the write.

```
w(x):
  ret = x.f;
  if (c0) ret.g = c;     // the write runs on some calls only
  return ret;
m(a):
  r = w(a);
  return r;
```

| Run | Facts | Result |
| --- | --- | --- |
| F, `w`, STAR start `x.*/∅` | `ret = x.f;` gives `ret.[ro-any]` (TR1); `ret.g = c;` gives `ret.[rw-any]` (TR7); the store joins both | row `x.*/∅ → ret.[rw-any]` D |
| F, `w`, must start `x.[any-taint]/∅` | without the write `ret.[any-taint]/∅` N; with it `ret.[any-taint]/{g}` N; the N store keeps the covering `/∅` only (N2b) | record `x.[any-taint]/∅ → ret.[any-taint]/∅` N |
| B, `m` (producer) | start `ret.*/∅` N; `r = w(a);` reads the record through its view `ret.*/∅ → x.[wo-any]` D (RV1) | row `ret.*/∅ → a.[wo-any]` D; pair (`a.[wo-any]`, `ret.*/∅`), kind `wo` |
| F, `m` (consumer) | start `a.*/∅` N; `r = w(a);` applies the row of `w`: `r.[rw-any]` D (CA10) | row `a.*/∅ → ret.[rw-any]` D, restricted at the exit `ret.*/∅` |

Values when the write runs: `a = o1`, `o1.f = o2`, `c = v` → `ret = o2`, `o2.g = v`: `ret.g` has no source in `a`.

| Option | Restricted row of `m` | For | Against |
| --- | --- | --- | --- |
| (a) keep the row kind | `a.*/∅ → ret.[rw-any]` D: sound | the restriction reads no kind (R0) | no refinement where it would hold |
| (b) P-K5: `rw` → `reverse(wo) = ro` | `a.*/∅ → ret.[ro-any]` D: false when the write runs; at a caller with a must added fact the key rule would produce a false N must fact | more `ro` rows where the producer saw every run | the producer saw only the run without the write (A2 fails); a proto-branch check first (B19) |

Preferred: (a): RF1, K9.

#### U-K16. The NZ4 shape (§5.1)

A FLOW row meets a TAINT exit in CURRENT: C2 gives every TAINT STAR start a FLOW twin `x.*/∅` N, the FLOW form
(`emitAdmissions` `RestrictedInitialPolicy.kt:77-79`; `canStoreInitial` `:123-126`: "a concrete STAR primary authorizes
exactly its FLOW companion"; VERIFIED). The rows of the FLOW form are restricted at the exit of the TAINT pair, and a
concrete exit mark meets `*` (`marksMeet` `Reference.kt:215-220`).

```
// the pair of m: (x.[rw-any](markT), ret.$(markT)), from a B row of m with the TAINT $ premise ret.$(markT)
k(p):
  r = m(p);       // caller facts p.*(markT)/∅ D and p.*/∅ N; C2 at the entry x.[rw-any](markT):
                  //   the TAINT STAR start x.*(markT)/∅ D and its FLOW form x.*/∅ N
  y = r.g;
m(x):             // the FLOW form x.*/∅ N
  ret = x.f;      // ret.[ro-any] D (TR1)
  ret.g = w;      // ret.[rw-any] D (TR7)
  return ret;     // row x.*/∅ → ret.[rw-any] D; at the exit ret.$(markT): x.*/∅ → ret.$ D (NZ3f)
```

Values: `x = o1`, `o1.f = o2`, `w = v` → `ret = o2`, `o2.g = v`. The row `x.*/∅ → ret.$` D says "`ret` may hold a value
of `x`": true (`o2` is `x.f`).

| Option | Stored row of `m` | `r`, then `y`, at `k` | For | Against |
| --- | --- | --- | --- | --- |
| (a) no `$` → `*` for a FLOW `$` made by a restriction, as for TAINT (NZE8) | `x.*/∅ → ret.$` D | `r.[rw-any]` D (`normalize`, DS14), then `y.[rw-any]`: sound | meets NZ-R1; TR3c and BR7c stay `ro`; no false must fact | a new shape in the store (a FLOW `$` D conclusion); the C2 difference at the next call (NZE6c, B21) |
| (b) CURRENT NZ4: `$` → `*` | `x.*/∅ → ret.*/∅` D: claims `ret·q = x·q` (false: `ret = o2`, not `o1`) | `r.*/∅` D, then `y.[ro-any]` (TR3c): false, `y = v` has no source in `p` | no shape change | a D STAR fact made by a widening; K1 at a caller can produce a false N must fact (NZE6a, `nz4_read_not_ro`) |

Preferred: (a): NZE6a, NZE8.

#### U-RO1. The route criterion for DV-N (§8.5)

```
k(b):
  s = m2(b);         // the added fact b.f.[any-taint]/∅ N is below the entry x.[any] of m2: C2 gives x.f.*/∅ and x.$
                     // m2: y = t.g; gives the row x.f.*/∅ → ret.[ro-any] D
  sink(s);
```

CURRENT: `s.[any]` D; the sink is reached in D, through the D reply, its witness and its demand rows. NEW (DV-N1, E16):
the produced `s.[any-taint]/∅` N; the sink is reached in N, and the D route is not made.

| Option | E16 | For | Against |
| --- | --- | --- | --- |
| (a) every reached sink stays reached (reports equal, or a sound precision gain, U-K9' (a)) | passes: the sink is reached in N | the gate that U-K9' (a) needs; DV-N removes D work (E5) | a route that only the D reply served goes; the prototype lost 50 OWASP routes (E5), not split by cause (B5) |
| (b) every CURRENT route stays | fails: the D route of `s` goes | the strictest check | it rejects every DV-N case, so the key rule acts only where SB1-SB3 hold |

Preferred: (a): E16 (the sink stays reached).

#### U-K6. Overlap with landed rules (§8.7)

```
k():                 // the caller premise is ZERO (SA1 acts) or not ZERO (SA1 does not act: D2)
  r = m(a);          // the added fact a.[any-taint]/∅ N
                     // m: row x.*/∅ → ret.[ro-any] D; the saved record x.[any-taint]/∅ → ret.[any-taint]/∅ N (R1)
```

CURRENT: `r.[any-taint]/∅` N (the record) and the D reply `r.[any]` D. SA1 drops the D reply at a ZERO premise. The key
rule replaces it by the produced `r.[any-taint]/∅` N, which the record result subsumes (SB1).

| Option | For | Against |
| --- | --- | --- |
| (a) keep every landed rule; SA1 first | no change to landed rules; SA1 also drops replies of rows that are not `ro`; the prototype measured disjoint replies | two rules can remove one reply at a ZERO premise |
| (b) another split (e.g. the key rule before SA1) | one rule per reply | changes a landed rule; no example gains |

Preferred: (a): no example changes under (b).

#### U-RO4. The O1 fixture is fed by `wo` and `rw` rows (E9)

```
doSome2(p, k):       // field limit 1; the STAR start arg(0).b.b.*/∅
  r.a = p;           // a cut: r.a.[wo-any] (CT1)
  r.b = t;           // a cut: r.b.[wo-any] (CT1)
  ret = inner(t2);   // the row arg(0).b.*/∅ → ret.[ro-any] D (CA1), the only `ro` row
```

The fixture cycle is fed by cut rows; the key rule reads only `ro` rows, so it does not end the cycle (POLICY run 13,
CURRENT and the prototype). OWASP (E5) is fed by `ro` rows, and the prototype ends it at run 7.

| Option | For | Against |
| --- | --- | --- |
| (a) keep the fixture as the O1 case; add a reduction of E5 as a key-rule fixture | each cycle class has a test | two fixtures |
| (b) replace the fixture by a reduction of E5 | one fixture, and the key rule ends it | the cycle fed by `wo` and `rw` rows has no test |

Preferred: no example decides; E9 shows that the fixture is not a key-rule case.

#### U-K6. Is SA still needed next to the key rule (§8.7)?

SA1 (landed: `spec/must-cover-apply-implementation.md` I.2) and the key rule (§2.3) both remove a D reply at a call. They
use different proofs.

| | Key rule | SA1 (with SA3, SA7; SA2, SA4 for blocks) |
| --- | --- | --- |
| Caller premise | any; an N must added fact | ZERO; a restricted forward run |
| Proof | the row is `ro`: each target location is read from the must region | another result of the same input leaf covers the reply: a saved must-record result (SA3) |
| Row kinds | `ro` only | every kind |
| From | the run where the `ro` row exists (run 1 too) | the run where the saved record exists |

```
k():                       // caller premise ZERO
  m = source();            // m.[any-taint]/∅ N
  r = pass(m);
  sink(r.g);
pass(x):
  if (c2) return x;        // copy: the must record x.[any-taint]/∅ → ret.[any-taint]/∅ N
  t = x.f;                 // ret.[ro-any] D (TR1)
  t.g = c;                 // ret.[rw-any] D (TR7): the row x.*/∅ → ret.[rw-any] D
  return t;
```

CURRENT at the call: the record result `r.[any-taint]/∅` N and the D reply `r.[any]` D of the `rw` row. The reply is
covered by the record result (the same leaf `m.[any-taint]/∅`).

| Option | `r.[any]` D | For | Against |
| --- | --- | --- | --- |
| (a) keep SA next to the key rule (landed) | removed by SA1 (the row is `rw`; the key rule does not act) | removes covered replies of every kind; measured: ends the acyclic baselines `rootMayRenewal` (run 9) and `globalCutGrowth` (run 5), with the key rule at runs 7 and 3; on the projects SA1 and the key rule removed disjoint replies (prototype: at the SA1 leaves the key rule removed 0 on OWASP and Conductor, 2 on Stirling, both also removed by SA1) | two rules remove D replies; where both act (an `ro` row under ZERO) the result is the same: the cover is in the fact set (SB1) |
| (b) drop SA; the key rule only | stays: one more D reply, its witness and its demand rows in each later run | one rule fewer | loses each SA1 removal of a reply that is not `ro` (this example; the project replies above); the baselines without SA are not measured (B26) |

Preferred: (a): the example above needs SA1.

#### U-K16 (round 23 form). The NZ4 shape and the FLOW form (§5.1)

**Why a TAINT demand has a FLOW twin (CURRENT, code VERIFIED).** The twin is the FLOW form: C2 adds `x.*/∅` N next to
each concrete-mark STAR start (`emitAdmissions` `RestrictedInitialPolicy.kt:77-79`). Source of the rule:
`spec/edge-subsumption-initial-emission-demand-intersection.md` §4 and example E19 of
`spec/subsumption-principal-examples-20261107.md` (8 Nov 2026).

| # | Fact | Source |
| --- | --- | --- |
| TW1 | a concrete-mark STAR start is D, so its rows are D: an N TAINT value that goes through them comes out D (not confirmed) | `intrinsicInitialLayer` `AdmittedInitial.kt:12-17` (`Tail.STAR`, `Concrete` → `DEMAND`); the 8 Nov design: no NORMAL promotion of a `T` identity (E19) |
| TW2 | a FLOW start is N, so its rows are N; a concrete-mark N fact reads them (`markSub(*, markT)`, C4) | `intrinsicInitialLayer` (otherwise `NORMAL`); `emitAdmissions` gives the twin `Layer.NORMAL` |
| TW3 | the FLOW demand at the same entry is not guaranteed: a demand is a requirement of the producer run, and a concrete-mark requirement (a sink with mark `T`, a run-1 mark answer) stays concrete; only a `*` pattern gives a `*` requirement | F72 (`spec/ap-history.md`) |
| TW4 | a FLOW demand next to each TAINT demand ("FLOW demand completion") was considered and not selected; the twin was selected | closing ledger of the 8 Nov examples |
| TW5 | other uses: a NORMAL FLOW row can cover the concrete rows of the same start (FLOW-backed cover); no other example in the 8 Nov record needs the twin; on Conductor (E29) it gave a FLOW start that was already there | design §3.3; E29 |

```
// E19: the only demand on clearF is the TAINT demand C.g.[any](T) from sinkT; there is no FLOW demand
void main() { sourceT(C.g.h); clearF(); sinkT(C.g.h); }   // the source gives C.g.h.$(T) N
void clearF() { C.f = null; }
// C2 at clearF: the TAINT STAR start C.g.*(T)/∅ D and its twin C.g.*/∅ N
//   TAINT row C.g.*(T)/∅ → C.g.*(T)/∅ D: C.g.h.$(T) N comes out D at sinkT: not confirmed
//   twin row  C.g.*/∅ → C.g.*/∅ N:       C.g.h.$(T) N comes out N at sinkT: confirmed
```

**Where the twin meets NZ4.** The rows of the twin are restricted at the exit of the TAINT pair. A FLOW row meets a
`$` exit only there: a FLOW pair has no `$` exit, because NZ1 re-keys a FLOW `$` premise to `*` in the producer run
(`normalizeFlowSummary` `FlowSummaryNormalization.kt:6-16`; INFERENCE: the exits are the premises of the stored
producer rows). So the NZ4 gap (NZE6) occurs only at twin rows.

```
// the pair of m: (x.[rw-any](markT), ret.$(markT)), from a B row of m with the TAINT $ premise ret.$(markT)
k(p):
  r = m(p);       // caller facts p.*(markT)/∅ D and p.*/∅ N; C2 at the entry x.[rw-any](markT):
                  //   the TAINT STAR start x.*(markT)/∅ D and its twin x.*/∅ N
  y = r.g;
m(x):             // the twin x.*/∅ N
  ret = x.f;      // ret.[ro-any] D (TR1)
  ret.g = w;      // ret.[rw-any] D (TR7)
  return ret;     // row x.*/∅ → ret.[rw-any] D; at the exit ret.$(markT): x.*/∅ → ret.$ D (NZ3f)
```

Values: `x = o1`, `o1.f = o2`, `w = v` → `ret = o2`, `o2.g = v`. The row `x.*/∅ → ret.$` D says "`ret` may hold a value
of `x`": true (`o2` is `x.f`).

| Option | Stored row of `m` | `r`, then `y`, at `k` | For | Against |
| --- | --- | --- | --- | --- |
| (a) keep the twin; a FLOW `$` conclusion made at a TAINT `$` exit stays `$` (no NZ4), as the TAINT row (NZE8) | `x.*/∅ → ret.$` D | `r.[rw-any]` D (`normalize`, DS14), then `y.[rw-any]`: sound | meets NZ-R1; no new demand (R0); TR3c, BR7c stay `ro` | a new shape in the store (a FLOW `$` D conclusion); the C2 difference at the next call (NZE6c, B21) |
| (b) keep the twin; CURRENT NZ4: `$` → `*` | `x.*/∅ → ret.*/∅` D: claims `ret·q = x·q` (false: `ret = o2`, not `o1`) | `r.*/∅` D, then `y.[ro-any]` (TR3c): false, `y = v` has no source in `p` | no shape change | a D STAR fact made by a widening; K1 at a caller can produce a false N must fact (NZE6a, `nz4_read_not_ro`) |
| (c) drop the twin; the hand-off gives each TAINT demand a FLOW demand | a FLOW pair with the exit `ret.*/∅` (NZ1): `x.*/∅ → ret.[rw-any]` D (NZ3a) | `r.[rw-any]` D, then `y.[rw-any]`: sound | no FLOW `$` conclusion; the FLOW demand is explicit | a new demand and a wider exit (`ret.*/∅` keeps rows that `ret.$` cuts): against R0; the FLOW demand admits added facts of every mark; a hand-off and C2 change outside this spec; not selected on 8 Nov (TW4) |

Preferred: (a): NZE6a, NZE8; (c) is a separate design.

#### U-K16 (round 24 form). The FLOW twin: when it is needed (§4); the NZ4 shape (§5.1)

Decided in round 25: drop the twin (NF1) and make the run-1 → run-2 static carry abstract (SC, spec §7.4). Correction (round 25): the Stirling stall in the table below is not a load effect; it recurs in twin-off launches (spec §7.4, G1).

Blurb: this part answers the round-24 question "is the twin a run-1/run-2 statics rule, or a general rule; when must C2
emit it?". Answer: by the code the need is general (TN below), but every measured need is a static value whose twin
comes from a D actual in backward run 2 (Role 2). No measured program needs the twin of an instance value or of an N
actual.

**Terms.** `a`: the added fact at the call (TAINT, mark `markT`, layer N or D). `d`: a demand entry of the callee with
mark `markT`. `s = emit(d, a)`: the primary start (C2). The twin (the FLOW form of the Notation): `s` with mark `*`, layer N, made when `s` is
a concrete STAR start (`emitAdmissions` `RestrictedInitialPolicy.kt:77-79`). The path companion: `x.p.$` (mark `*`) N,
made when `d = x.p.[any]` and `a` is below `x.p` (`:80-83`).

| # | Fact (CURRENT) | Source |
| --- | --- | --- |
| TW1 | a concrete STAR start is D, so its rows are D | `intrinsicInitialLayer` `AdmittedInitial.kt:12-17` |
| TW2 | a FLOW start is N, so its rows are N; an N TAINT fact reads them with its own mark (`markSub(*, markT)`, C4) | `intrinsicInitialLayer`; `emitAdmissions` gives the twin `Layer.NORMAL` |
| TW3 | a reply is D when its start or its row is D | `applyMatchedCombinationPart` `Summary.kt:259-262`; targets: `applyTarget` `RunMethodCallServices.kt:515-517` |
| TW4 | an EXACT or MUST start takes the layer of `a`; a STAR start is D whatever the layer of `a` | `admissionLayer` `AdmittedInitial.kt:19-31` |
| TW5 | a static start of run 1 is D, and every fact of a backward run is D | `canonicalAdmission` `AdmittedInitial.kt:33-37` (`run1Demand`); census: no N actual in a backward run |
| TW6 | the twin is N also for a D actual; its rows are saved as N FLOW records, and a later run applies them to N values | `Run1StaticDriverSafetyTest` B2/F3: "F3 must actually apply that opposite-direction NORMAL provider" |
| TW7 | a FLOW demand at the same entry is not guaranteed (a concrete-mark requirement stays concrete); "FLOW demand completion" was considered and not selected on 8 Nov 2026 | F72 (`spec/ap-history.md`); closing ledger of the 8 Nov examples |

**Claim TN (INFERENCE from TW1-TW6).** Let `a` be N at a call of `m`. A result of `a` through `m` is N only through an N
start that admits `a` (TW3). The N starts are: an EXACT or MUST start of `a` (TW4), a FLOW start (the twin, the path
companion, a start of a FLOW demand), and a saved N record (TW6). So the twin is needed for an N result of `a` when all
of these are true:

- N1: every start that C2 gives for `a` at `m` is a concrete STAR start (the rows C5, C6, C12 below);
- N2: the value of `a` goes through a row of `m` below the start path (a read of `x.p.f` or deeper), not as the whole
  object `x.p` (INFERENCE: the path companion `x.p.$` N carries a move of `x.p`);
- N3: no other N start admits `a` (no FLOW demand at the entry; no deeper demand that gives an EXACT or MUST start);
- N4: no saved N record of an earlier run serves the same transport.

If one of N1-N4 is false, the twin of this call is not needed for `a`. The twin of a D actual is needed only through
its records (TW6, Role 2), for a later N value for which N1-N4 are true.

C2 cells (forward restricted run unless said; `d` has mark `markT`; the column "N `a` without the twin" applies N2-N4):

| # | `d` | `a` | Primary `s`, layer | Twin | N `a` without the twin |
| --- | --- | --- | --- | --- | --- |
| C1 | `x.p.[any]` | at `x.p`, `$` | `x.p.$(markT)`, layer of `a` | no | N kept |
| C2 | | at `x.p`, `[any-taint]/E` | `x.p.[any-taint](markT)/E`, layer of `a` | no | N kept |
| C3 | | at `x.p`, `[any]` (D) | `x.p.*(markT)/∅` D | yes | `a` is D |
| C4 | | one field below (`x.p.f.$`) | `x.p.f.$(markT)`, layer of `a` | no | N kept |
| C5 | | two or more fields below, `$` | `x.p.f.*(markT)/∅` D | yes | **D** |
| C6 | | below, `[any-taint]` | `x.p.f.*(markT)/∅` D | yes | **D** |
| C7 | | below, `[any]` (D) | `x.p.f.*(markT)/∅` D | yes | `a` is D |
| C8 | | above, `[any-taint]/E` that admits `x.p` | `x.p.[any-taint](markT)/E`, layer of `a` | no | N kept |
| C9 | | above, `[any]` (D) | `x.p.*(markT)/∅` D | yes | `a` is D |
| C10 | | above, `$` | none | no | no start |
| C11 | `x.p.*(markT)/E` | at `x.p` | `x.p.$(markT)`, layer of `a` | no | N kept |
| C12 | | below, backward run 2 | `x.p.*(markT)/E` D | yes | `a` is D (TW5) |
| C13 | | below, run 3 or later | none | no | no start (records only) |
| C14 | | above, `[any]` or `[any-taint]` | `x.p.$(markT)`, layer of `a` | no | N kept |
| C15 | `x.p.$(markT)` | at `x.p`; above, `[any]` or `[any-taint]` | `x.p.$(markT)`, layer of `a` | no | N kept |
| C16 | | below | none | no | no start (records only) |

With the decided C2 changes: at an `[ro-any]` TAINT entry ES2 gives no start below the entry (§4.2), so C5-C7 do not
occur there; at `[wo-any]` and `[rw-any]` entries they stay.

Two roles follow:

- Role 1 (the same call, N actual): C5, C6. General by the code: the cell depends only on the depth of `a` under `d` and
  on its tail, not on the base.
- Role 2 (records): the twin of a D actual (C3, C7, C9, C12) makes N FLOW records (TW6). A later N value uses them when
  C2 gives it no start (C13, C16) or no N start. Statics are here: a static value is D in run 1 and in run 2 (TW5), so
  in these runs only the twin makes N rows for it. E19 and E20 are this role.

```
// E19 (8 Nov): Role 2, static. The only demand on clearF is the TAINT demand C.g.[any](T) from sinkT.
void main() { C.g.h = sourceT(); clearF(); sinkT(C.g.h); }   // main@0, main@1, main@2
void clearF() { C.f = null; }                                  // does not touch C.g
```

Trace (MEASURED: `TwinProbeStaticCopyTest`, the program of the `Run1StaticDriverSafetyTest` B2/F3 case, field limits
1, 1, 2, run 1 in GROUP mark mode; prototype `proto/flow-twin-20261204`):

| Run | With the twin (CURRENT) | Without the twin |
| --- | --- | --- |
| F1, limit 1 | the source is cut to `C.g.[any](G)` D (group mark); at `sinkT` a provisional candidate; demand pair of `main`: `C.g.[any](G) → ZERO` | the same |
| B2, limit 1 | at `main@2` the demand fact `C.g.[any](T)` D; C2 at `clearF`: the TAINT STAR start `C.g.*(T)` D (C3) and the twin `C.g.*` N; both reach the end of `clearF`. The static carry gives each start the identity pair (`DemandStore.staticCarry` `:403-408`). C5 rejects the TAINT row `C.g.*(T) → C.g.*(T)` D: a STAR start under a STAR entry needs a path shorter than the field limit in run 2 (`canEmitInitial` `:102-103`; `C.g` has 1 counted field, the limit is 1). C5 admits the twin row `C.g.* → C.g.*` N (`canStoreInitial` `:117`, the EXACT image). The twin row carries `C.g.[any](T)` D back over the call to `main@0`: the source is hit; run-3 demand of `main`: `C.g.[any](T) → ZERO` | C5 rejects the TAINT row; `clearF` has no row; the demand fact stops at `main@1`; the source is not hit; run-3 demand of `main`: `ZERO → ZERO` only |
| F3, limit 2 | the source gives `C.g.h.$(T)` N at `main@0`; `clearF` is not analyzed; the saved twin row is applied as a record view (`C.g.* → C.g.*` N): `C.g.h.$(T)` N at `sinkT`: confirmed | no source permission: no fact in `main`; no finding |

So the twin row is the only row of `clearF` in run 2, and the only record of `clearF` in run 3. In run 2 it carries the
demand to the source; in run 3 it carries the N fact to the sink.

**Measurements (MEASURED, 4 Dec 2026, prototype `proto/flow-twin-20261204` `1cdcb7b20` and the partial switch
`opentaint.protoTwin`).** "off" = no twin emission and no C5 image of a twin; the partial arms drop the emission only.

| Arm | Dropped | Result |
| --- | --- | --- |
| dataflow suite | all | 34 of 2,837 fail: 25 pin the twin (emission, C5, hand-off rows); 7 closure tests read a packed concrete STAR relation (`NeutralRelationBatch`, a FLOW geometry with its mark set) as an extra FLOW start (INFERENCE: representation, the relations keep their marks); 2 static Role-2 cases: E20 (`LoopBlocksIntegrationTest` two loops: the finding is lost) and B2/F3 (`Run1StaticDriverSafetyTest`: a copy without the record assertions reports nothing) |
| jvm suite, rule suite | all | 474/474; rule suite OK 786, FP 0, FN 0, 519 SARIF results, as CURRENT |
| OWASP | all | SARIF equal (2,633); routes equal to a CURRENT launch (8,930) |
| Conductor | all | SARIF byte-identical (7); routes equal (90); the same end (run-8 timeout) |
| Stirling | all | 4 results lost (`AuthController:135`, `InviteLinkController:391`, `UserController:753`, `:768`; 2 confirmed, 2 provisional); 18 N routes lost (`AuthController#login`, `InviteLinkController#validateInviteToken`); 2 of 2 launches; launch 1 also stalled at run 9 (load 28), launch 2 ended at run 11 in 1 min 12 s (CURRENT 1 min 29 s), so the stall is not a twin effect |
| Stirling, stop at run 5 | all; emission only | the same 4 results lost, at run 5 (32 → 30 confirmed reports) |
| | N actuals | no change (34 results, 1,317 routes) |
| | D actuals | the same 4 lost |
| | static actuals | the same 4 lost |
| | instance actuals | no change |
| | static, backward runs | the same 4 lost |
| | static, run 2 only | the same 4 lost, the same 18 routes lost |
| | static, forward runs | no change |
| the two static fixtures (E20; B2/F3 copy) | all; static, run 2 only; static, backward runs | both findings lost |
| | static, forward runs | both kept |
| probes (`TwinProbeTest`, 96 cases, stops at runs 3, 5, 7, 21) | all | no change in any case. The callee moves the whole object (48 cases) or reads two fields below the argument (24): C2 offers no twin. The callee has an inner sink `x.[any](T)` (24): C2 offers Role-1 twins (N actual, instance, C5 and C6, runs 3-9); the finding is confirmed at the same run without them, when a deeper demand gives an EXACT or MUST start |

Census of the C2 offers with a twin (CURRENT, full launches): Stirling 1,630 for N actuals (1,314 instance, 316 static)
and 25,450 for D actuals (14,603 static, 5,738 of them in backward run 2); OWASP 284 for N actuals (all instance) and
14,062 for D actuals (13,947 static, all in backward run 2). Run-2 demand edges: Stirling 265,840 with the twin, 171,516
without it, 171,515 without the static twins only (35% are made by static twins); Conductor 477,920 with the twin,
275,016 without it (42%).

**Answer to "statics only or general".** By the code, general: Role 1 (C5, C6) and Role 2 do not read the base. By the
measurements, static only, and in run 2 only: the twins that change a result are the twins of static D actuals in
backward run 2 (Role 2: E19, E20, the B2/F3 test, Stirling). To drop only these twins gives every measured loss; to
drop the static twins of forward runs, the twins of N actuals or the twins of instance values changes no result. So the
run-2 statics handling (TW5: a static value is D until run 3) is the one measured user of the twin. Role 1 is not
observed: in the inner-sink probe C2 offers it, and the report is the same at the same run without it (MEASURED); the
finding comes when a deeper demand in a later run gives an EXACT or MUST start (N3).

**Where the twin meets NZ4.** The rows of the twin are restricted at the exit of the TAINT pair. A FLOW row meets a
`$` exit only there: a FLOW pair has no `$` exit, because NZ1 re-keys a FLOW `$` premise to `*` in the producer run
(`normalizeFlowSummary` `FlowSummaryNormalization.kt:6-16`; INFERENCE: the exits are the premises of the stored
producer rows). So the NZ4 gap (NZE6) occurs only at twin rows.

```
// the pair of m: (x.[rw-any](markT), ret.$(markT)), from a B row of m with the TAINT $ premise ret.$(markT)
k(p):
  r = m(p);       // caller facts p.*(markT)/∅ D and p.*/∅ N; C2 at the entry x.[rw-any](markT):
                  //   the TAINT STAR start x.*(markT)/∅ D and its twin x.*/∅ N
  y = r.g;
m(x):             // the twin x.*/∅ N
  ret = x.f;      // ret.[ro-any] D (TR1)
  ret.g = w;      // ret.[rw-any] D (TR7)
  return ret;     // row x.*/∅ → ret.[rw-any] D; at the exit ret.$(markT): x.*/∅ → ret.$ D (NZ3f)
```

Values: `x = o1`, `o1.f = o2`, `w = v` → `ret = o2`, `o2.g = v`. The row `x.*/∅ → ret.$` D says "`ret` may hold a value
of `x`": true (`o2` is `x.f`).

| Option | Stored row of `m` | `r`, then `y`, at `k` | For | Against |
| --- | --- | --- | --- | --- |
| (a) keep the twin; a FLOW `$` conclusion made at a TAINT `$` exit stays `$` (no NZ4), as the TAINT row (NZE8) | `x.*/∅ → ret.$` D | `r.[rw-any]` D (`normalize`, DS14), then `y.[rw-any]`: sound | meets NZ-R1; no new demand (R0); TR3c, BR7c stay `ro` | a new shape in the store (a FLOW `$` D conclusion); the C2 difference at the next call (NZE6c, B21) |
| (b) keep the twin; CURRENT NZ4: `$` → `*` | `x.*/∅ → ret.*/∅` D: claims `ret·q = x·q` (false: `ret = o2`, not `o1`) | `r.*/∅` D, then `y.[ro-any]` (TR3c): false, `y = v` has no source in `p` | no shape change | a D STAR fact made by a widening; K1 at a caller can produce a false N must fact (NZE6a, `nz4_read_not_ro`) |
| (c) drop the twin; the hand-off gives each TAINT demand a FLOW demand | a FLOW pair with the exit `ret.*/∅` (NZ1): `x.*/∅ → ret.[rw-any]` D (NZ3a) | `r.[rw-any]` D, then `y.[rw-any]`: sound | no FLOW `$` conclusion; the FLOW demand is explicit | a new demand and a wider exit (`ret.*/∅` keeps rows that `ret.$` cuts): against R0; the FLOW demand admits added facts of every mark; a hand-off and C2 change outside this spec; not selected on 8 Nov (TW7); without a FLOW demand the drop loses 4 Stirling results and 2 static fixtures (Measurements) |
| (d) emit the twin only for a static actual in backward run 2 (the measured need); keep `$` as (a) at these rows | no twin at `m` (an instance base): only the TAINT row | as the TAINT row of (a) | the rule matches every measured need; fewer FLOW starts (Stirling: 12,161 instance offers) | Role 1 and Role 2 stay possible for instance values by the code (TN); no measured gain (Stirling to run 5: time 1 min 6 s against 1 min 9 s, the same run-2 demand); not gated on OWASP, Conductor or the suites |

Preferred: (a): no measured case changes with (a), and NZE6a, NZE8 hold; (d) is the narrow form of (a) without a measured gain; (c) is a separate design and needs a FLOW demand for the static run-2 case.

## 10. Text moved out of the spec (round 27, 4 Dec 2026)

Blurb: round 27 compacted `spec/any-kinds.md` to the rules in force. The blocks below are the spec text as it was
before round 27, word for word, so that the history keeps every measurement, rejected variant and decision row.

### 10.1 §7.4 The run-1 → run-2 static carry (round 26 form: root cause, gate, G1)

##### 7.4 The run-1 → run-2 static carry (SC, NEW, U-K16 DECIDED)

Blurb: run 1 does not take a static value through a callee or a loop block. The run-1 → run-2 hand-off sets the shared
static carry instead: in run 2 a static fact at a call asks the callee for the flow of its own slot. CURRENT gives the
carry the mark of the fact, so a static `[any](markT)` fact gets a concrete STAR start, which C5 rejects, and only the
FLOW form (the twin) carries its value (U-K16 E19, history §9). NEW: the C2 carry has the mark `*`. That is the run-2
form of the FLOW start that run 1 gives an instance value. With it the static twin has no job (NF1b, §4).

Root cause (MEASURED: `TwinProbeStaticCopyTest`, the static test and its instance copy, proto/flow-twin-20261204
81b80d230 and 50727aa3b; the program is E19: `sourceT(C.g.h); clearF(); sinkT(C.g.h);` with `clearF() { C.f = null; }`;
the instance copy passes `l0.g` to the callee as `x`):

| # | Value | Run 1 (F) | Hand-off 1 → 2 | Run 2 (B) at the call of the callee | Run 3 (F) |
| --- | --- | --- | --- | --- | --- |
| SCR1 | instance (`l0.g` passed as `x`) | the FLOW start `x.*/∅` N; the row `x.*/∅ → x.*/{f}` N | the FLOW pair (`x.*`, `x.*`) | the FLOW start `x.*/∅` N; its rows are N and are saved as records | the N value crosses through the saved FLOW record |
| SCR2 | static (`C.g`), CURRENT | no start: the static walker does not take a static value into a callee (`erasesRun1StaticSummary` `BlockRunState.kt:973-975`; the row becomes a guidance seed, `:943-944`) | no pair; the shared static carry (`HandOff.kt:125`) | C2: the carry entry `C.g.[any](markT)` gives the concrete STAR start `C.g.*(markT)/∅` D and the twin `C.g.*/∅` N. C5 builds the carry from the start, `C.g.*(markT)/∅`, and rejects it (the run-2 STAR/STAR clause needs `1 < 1`: `canEmitInitial` `RestrictedInitialPolicy.kt:101-104`). The twin row is the only row of the callee | the saved N record of the twin carries the value; without the twin the finding is lost |
| SCR3 | static (`C.g`), NEW | as SCR2 | the carry, now with the mark `*` in C2 (SC1) | C2: the entry `C.g.[any](*)` gives `C.g.*/∅` N; C5 admits it under its own carry `C.g.*/∅` (the EXACT image, `canStoreInitial` `:114-120`) | as SCR1 |

So the twin was the missing abstract start of SCR2, and the fix belongs to the carry, not to C2.

```
SC1  carryC2(a) := (g, g),  g := guidancePattern(a) with the mark *     -- C2, from the added leaf a (DemandStore.initials :177)
SC2  carryC5(j) := CURRENT: (guidancePattern(j), the same)               -- C5 route 3, from the start j (DemandStore.intersect :253)
SC3  run 2 only (CURRENT: validateIncoming :98); the carry rows cross to run 3 as records and pairs (H3, H4)
```

| # | Static added fact (run 2) | C2 start: CURRENT | C2 start: NEW (SC1) | C5 (SC2, CURRENT) | Label |
| --- | --- | --- | --- | --- | --- |
| SC1a | `S.p.[any](markT)` D (every static fact of the B run 2 is D, TW5) | `S.p.*(markT)/∅` D and the twin `S.p.*/∅` N | `S.p.*/∅` N | `S.p.*/∅`: admitted by the EXACT image; exit `S.p.*/∅` | CHANGED: one start, N |
| SC1b | `S.p.$(markT)` | `S.p.$(markT)`, the layer of the fact | `S.p.$` N | `S.p.$`: admitted; exit `S.p.$` (mark `*`) | CHANGED: a FLOW `$` start |
| SC1c | a FLOW fact (mark `*`) | CURRENT | same: the mark is already `*` | CURRENT | CURRENT |
| SC1d | a TAINT start of a hand-off pair at `S.p` | — | — | its own carry (CURRENT), and its own pair | CURRENT |

| # | Claim | Content | Status |
| --- | --- | --- | --- |
| SC-C1 | the measured need is served | the static test of E19 (the B2/F3 copy) and E20 (`LoopBlocksIntegrationTest`, two loops) report their findings with the twin off | MEASURED (`protoCarry=flow`, 50727aa3b) |
| SC-C2 | C5 admits the starts of SC1 | `S.p.*/∅` (mark `*`, `∅`): the run-2 STAR/STAR clause fails, the EXACT image `S.p.$` under `S.p.*/∅` passes (`canStoreInitial` `:114-120`; `canEmitInitial` `:97-100`); `S.p.$`: EXACT under EXACT | VERIFIED (code read); MEASURED by SC-C1 |
| SC-C3 | NZ4 at the carry rows | SC1b makes a FLOW `$` start with the FLOW `$` exit `S.p.$` (SC2): an `[any]` conclusion at `S.p` becomes `$` (NZ3f) and then `*` (NZ4). CURRENT has the same input for a FLOW `$` static fact; SC1b adds the `$(markT)` facts | INFERENCE; B14 counts them |
| SC-C4 | no TAINT start from the C2 carry | a TAINT fact reads the FLOW rows of its slot with its own mark (C4, `markSub(*, markT)` `Reference.kt:39`), as it reads the run-1 FLOW records of an instance value (SCR1). TAINT starts at a static slot come only from hand-off pairs (SC1d) | INFERENCE |
| SC-C5 | less demand | the FLOW starts give N rows (records, H3) where no statement makes a D fact; the CURRENT carry made a D pair per static slot fact | MEASURED: run-2 demand edges, below |

| # | Risk | Effect | Check |
| --- | --- | --- | --- |
| SC-K1 | a mark event of the callee on the slot (a cleaner of one mark, an `IsMarked` condition) is not read by a FLOW row; the CURRENT TAINT `$` start of SC1b read it | a TAINT fact passes where CURRENT cleaned it: a possible extra finding (precision, not soundness); the same trade-off as SCR1 | the gate: reports equal |

Rejected variant SC' (one pair per slot, entry `S.p.[any](*)`, exit `S.p.*(*)/∅`, read by C2 and C5;
`protoCarry=flow2`, c518feff4): it also gives a FLOW STAR static fact the start `S.p.*/∅` (CURRENT: `S.p.$`) and keeps
the conclusions below and above `S.p` at C5. Results are equal (Stirling to run 5, OWASP, Conductor, the suites), but
on Stirling backward run 6 times out in 2 of 2 launches (CURRENT 3-5 s): about 650,000 C2 queries at
`GeneralUtils#saveKeyToSettings` and about 140,000 at each `ApplicationProperties$Security$OAUTH2` setter, the static
configuration objects. Run 4 analyzes 427 methods (CURRENT 95). SC1 changes only the mark and keeps every C2 geometry
and C5.

Code (NEW): at `DemandStore.kt:177` C2 offers the carry entry with the mark `*` (`guidancePattern(leaf)` with
`MarkSlot.STAR`); `staticCarry` stays for C5. No other site changes.

Gate (twin off unless said; `cen` = CURRENT launches):

| Arm | SC1 alone, the twin kept (`protoCarry=flow`) | SC1 + NF1 (`protoTwin=off`, `protoCarry=flow`) | NF1 only (`protoTwin=off`) | SC' + NF1 (`flow2`, rejected) |
| --- | --- | --- | --- | --- |
| dataflow suite (2,837-2,841 tests) | 0 failures (2,841 tests) | 32 failures, all in the 34 of NF1 only: 25 twin pins, 7 closure tests that read a packed relation; E20 and the B2/F3 static test pass | 34: the 32 and the two static fixtures E20, B2/F3 | 33: the 32 and `DemandRelativeRestrictionTest` (it pins the concrete carry of a TAINT start) |
| jvm suite; rule suite | 0 failures (474 tests); OK 786, FP 0, FN 0 | 0 failures; OK 786, FP 0, FN 0 | as CURRENT | as CURRENT |
| Stirling to run 5 | see the full launches | SARIF and routes equal to CURRENT (34 results, 2 provisional; 1,317 routes, the same digest); 57 s (CURRENT 1 min 9 s); run-2 demand 20,473 (CURRENT 265,840) | 4 results lost (U-K16) | equal; run-2 demand 21,283 |
| OWASP | SARIF equal (2,633), run 11 complete in 3 min 6 s (CURRENT 3 min 2 s, the same run-1 control); 3,149 sinks; run-2 demand 13,645 | SARIF equal (2,633), run 11 complete; 3,149 sinks (CURRENT 3,149); routes 8,979 (CURRENT launches 8,930-8,975); run-2 demand 13,658 (CURRENT 18,974) | SARIF equal; routes 8,930 | SARIF equal; routes 8,958; run-2 demand 13,658 |
| Conductor | SARIF byte-equal to CURRENT (7 results), routes equal (90, the same digest); run-8 timeout as CURRENT; run-2 demand 45,334 (CURRENT 477,920) | — | SARIF and routes byte-equal to CURRENT; run-8 timeout as CURRENT; run-2 demand 275,016 (CURRENT 477,920) | SARIF and routes byte-equal; run-8 timeout; run-2 demand 44,932 |
| Stirling, full | SARIF and routes byte-equal to CURRENT (34 results, 2 provisional; 1,320 routes, the same digest); run 11 in 1 min 21 s (CURRENT 1 min 26 s); run-2 demand 20,485 (CURRENT 265,857) | 2 of 3 launches end at run 11 with SARIF and routes byte-equal to CURRENT (the same digest), 1 min 15 s and 1 min 52 s; the G1 launch stops at the time limit in run 9 and loses 2 results (UserController:753, :768) and the 2 provisional ones | 4 results lost (U-K16) and G1 | — |
| Stirling, run-7 storm (G1) | 0 of 6 launches | 1 of 7 launches | 2 of 6 launches | run 6 times out, 2 of 2 |

G1 (open, fixed later; round 26: SC1 and NF1 stand without it): with the twin off, C2 sometimes gets about 1.4 M offers in Stirling run 7 (CURRENT about
3-8 k); then run 7 takes 2 min (CURRENT 1-2 s) and run 9 times out (17 min). The offers are D `[any]` actuals below
`[any]` entries of instance values. The queries are at `EmlProcessingUtils#decodeMimeHeader` (1,586,012; CURRENT about
20,000), in a loop block that replays saved records (`LoopOutputRestriction`, thread dump).

| # | Fact | Status |
| --- | --- | --- |
| G1a | the storm is one event of run 7 with a fixed size: 1,401,956-1,410,259 offers in all 3 storms; runs 2-6 of a storm launch have the offers and demand edges of a clean twin-off launch | MEASURED |
| G1b | the twin adds work in every run: run-2 demand 265,8xx (twin on) against 171,5xx (twin off); run 6: 781-858 against 459-542 demand edges; C2 offers in run 6: 63 against 43 | MEASURED |
| G1c | twin off: 3 storms in 13 launches; twin on, the same code (CURRENT and SC1 alone): 0 in 13 (Fisher p ≈ 0.11). The link to the twin is weak | MEASURED |
| G1d | older twin-on code (30 Nov - 1 Dec, 28 launches to run 11) had one stall: `stirling-parent-3`, run 9 3 min, run 11 timeout with no new events; its method is not known (no per-method count in that build) | MEASURED; same defect: unknown |
| G1e | a twin row removes other rows only through LJ4 (§6): `removeFlowCovered` drops from a TAINT summary the `[any]` leaves that the FLOW summary of the same path covers, and all marks at one path share one FLOW start | VERIFIED (code read, `FlowBackedCoverage.kt:39-55`); its role in G1: INFERENCE, not checked |
| G1f | effect on results: the SC1 + NF1 storm launch `off-flow-st-1` ends with 32 results and 0 provisional (CURRENT 34 and 2); lost: UserController:753, :768. A time-limit effect, not a rule effect: the 2 full SC1 + NF1 launches without a storm (`off-flow-st-2`, `-3`) keep all results and routes | MEASURED |

So G1 is an order-dependent trigger inside run 7, not more steady work without the twin (G1a, G1b). Its effect today:
a storm launch stops at the time limit in run 9 and loses the results that later runs confirm (G1f). Later work: catch
a storm with a count of distinct and repeated offers at `decodeMimeHeader`, and more twin-on replicates. SC1 alone (the
twin on): no storm in 6 launches (two under load 45: run 6 36 s, run 7 8.5 s, 8,327 offers), no result change.

### 10.2 §10 Decisions (10.1), the open question U-K24 (10.2) and the proposals P-K1..P-K3 (10.3)

#### 10. Decisions and open questions

##### 10.1 Decided

| # | Decision | In this spec |
| --- | --- | --- |
| meaning | a kind is relative to the premise instance; the caller has no requirement on it | K.1; the losses Q1, Q5 (§8.4) |
| R3-4 | the maximal sound kind at every creation site: `rw` only where `ro` and `wo` both fail; no new flags | §1-§3; the key rule in the produce form (§2.3) |
| R3-5 | no new entity for the MUST added fact in C2 | §4: C2 as CURRENT, except ES1d and ES2d (a `$` start) |
| pair kind | a demand entry has a kind: the pair kind | §7.3; the kind columns of §4 and §5 |
| NZ | the summary edge normalization is a part of the spec; its fix changes NZ steps, not the statement rules | §5.1, NZ-R1-NZ-R3 |
| U-K1 | (a) the conservative join; a re-delivery on every kind change; a cover joins the lifted kind of the covered row; `[ro-any]` does not cover `ret.f` with its own kind | K.4; §6 LF1-LF9, ST1-ST11, LJ1-LJ10; DV1 |
| U-K4 | keep `wo` | §8.2; ES3 reads it as a pair kind |
| U-K5 | (b) no slot `[ro-any]/excl` | TR7, BR6, CL3 give `rw` after a write or a cleaner below |
| U-K9' | (a) accept DV-N in the produce form; a report change is allowed where the produced fact is sound (`key_produce_sound`) | §8.3, §8.5; B9 before it lands; routes: U-RO1 (a) |
| U-K10 | (b) a widening keeps the D STAR fact (CURRENT) | TR3a', BR7a: `rw` in run 1 |
| U-K11 | (b) a read below a D STAR fact is `ro` in later runs; the TAINT array-element cleaner takes the FLOW rule | TR3, BR7, CA14, CL10; DV5 |
| U-K12 | (a) fix only CL10; the other TAINT cleaner rows are known issues | §12.1 KI1, KI2 |
| U-K13 | (a) the key rule fires only for an N must added fact | K7 |
| U-K15 | NZ1 keeps the kind; `wo` turns into `rw` where an exclusion is lost (LX), at a call | §5.1 NZ1, LX; §2.1 CA15, CA16, CA19; at a cut: U-K23 |
| U-K18 | (a) a TAINT `[ro-any]` entry gives only the `$` start at or above the entry, and none below it | §4.2 ES2 |
| U-K20 | (a) no `$` companion below a `[wo-any]` entry; an `[rw-any]` entry keeps it | §4.3 ES3; EM1 |
| U-K3 | (a) N0: a FLOW must record stays an N record; `mustRec_iff_ro` is its meaning | §8.6 |
| U-K7 | (a) a start fact (identity) is stored as `ro` | S1, S3; DK4 |
| U-K17 | (a) at a FLOW `[ro-any]` entry the consumer run analyzes the callee with a `$` start, and NZ1 normalizes the summary to `*` | §4.1 ES1a-ES1g; the gap ES-S5 is the CURRENT gap of a STAR entry (B23) |
| U-K19 | (a) the C2 entry index keeps `entryKind`, a payload outside the key | PD5, H6, ESD2, PO-E2-7 |
| U-K22 | (a) `exact_into` for a `$` caller fact of a TAINT `$` start | §2.1 `callKind`, CA20 |
| U-K23 | (a) a cut of a `$/E` fact, `E ≠ ∅`, in a FLOW `$` start gives `rw` | §1 CT6x, CT8x; LX |
| U-K14 | (a) the restriction keeps the row kind; the pair kind does not refine it | §5 RF1, RF2 |
| U-RO1 | (a) DV-N keeps every source/sink pair; a route of a kept pair can go | §8.5 DV-N; E5: SARIF equal, 50 routes lost |
| U-RO4 | (a) an example that the kinds do not fix is accepted (loop cases first): the O1 fixture stays a loop case; the key rule has its own test (a reduction of E5) | E9 |
| U-K6 | (a) keep SA (SA1-SA4, SA7) next to the key rule; SA1 first | §8.7; SA1 removes covered replies of every row kind, the key rule only of `ro` rows |
| Q-E1 | (b) C2 as CURRENT: a MUST added fact keeps the must start at `[wo-any]` and `[rw-any]` entries; so Q1 and Q5 stay (U-K8) | §4 matrices; §8.4 |
| U-K16 | drop the FLOW twin; fix its measured need at the run-1 → run-2 hand-off (user, round 25: "properly design the fix during the 1->2 handoff"; "we don't need to emit such twins anymore") | §4 NF1; §7.4 SC1-SC3 (SC' rejected: run-6 timeout); NZ4 stays only at the static carry rows (SC-C3); ES2: U-K24; G1 fixed later (round 26) |

##### 10.2 Open questions

Each question has one motivating example: the code, the facts, and the result of each option. "Preferred" names the
option that the examples of this spec support.

###### U-K24. ES2 without the FLOW form (§4.2)

Blurb: ES2 (DECIDED, U-K18 (a)) gives a TAINT `[ro-any]` entry only the `$` start at or above it, and none below it:
the FLOW side serves the value flow below the entry (E2-S2). PO-E2-4 proved that a FLOW side exists by the twin: "a
TAINT STAR start has its FLOW form". NF1 removes the twin, so this discharge goes. The question: does ES2 stay, and on
which proof?

```
// producer, F run k-1: the TAINT pair (x.*(markT)/∅, …) at m gives the start x.*(markT)/∅ D
m(x):
  ret = x.f;        // row x.*(markT)/∅ → ret.[ro-any](markT) D (TR3) → B pair (ret.[ro-any](markT), x.*(markT)/∅)
  return ret;       // CURRENT: also the twin x.*/∅ N → row x.*/∅ → ret.[ro-any] D → FLOW pair (ret.[ro-any], x.*/∅)
// consumer, B run k:
k(a):
  r = m(a);         // the B added fact r.g.*(markT)/∅ D: below the entry ret (ES2f)
  sink(r.g);
```

Values: `a.f = o2`, `o2.g = v` (`v` has `markT`) → `r = o2`, the sink reads `v`.

| Arm | Starts at `m` for `r.g.*(markT)/∅` | The route `a.f.g` → sink |
| --- | --- | --- |
| CURRENT | `ret.g.*(markT)/∅` D, its FLOW form `ret.g.*/∅` N, the companion `ret.$` N | kept |
| ES2 with the twin (as decided) | none from the TAINT entry; the FLOW pair of the twin gives `ret.$` N (ES1f), its row `ret.*/∅ → x.f.*/∅` N | kept |
| ES2 with NF1, a FLOW pair or a FLOW record of `m` at `ret` or above (for example from the run-1 FLOW start of `m`) | as the line above | kept |
| ES2 with NF1, no FLOW pair and no FLOW record | none | lost: the demand does not reach `a.f.g` |
| NF1 without ES2 | `ret.g.*(markT)/∅` D | kept |

| Option | Rule | For | Against |
| --- | --- | --- | --- |
| (a) keep ES2; discharge PO-E2-4 again without the twin | the FLOW side of a TAINT pair comes from the FLOW start of the same callee: run 1 starts every reached call with a FLOW start, and its D rows cross as FLOW pairs and its N rows as records (F70); a FLOW pair at or above the entry serves a deeper TAINT entry. Then the PO-E2-4 check on the proto branch (count the TAINT `[ro-any]` pairs with no FLOW pair at or above the entry and no FLOW record; expect 0) | keeps the user argument of U-K18 (a) ("the Flow demand would exist, or a corresponding Flow summary record"); the check was already planned (B24) | the induction over runs is INFERENCE (a FLOW start that is not reached again in a later run leaves only its old records); a count above 0 sends ES2 to (b) |
| (b) withdraw ES2, ES2d included | a TAINT `[ro-any]` entry gives the starts of a `[rw-any](markT)` entry (CURRENT without the FLOW form) | no proof obligation; R0 holds (no start added) | loses the ES2 gain (fewer TAINT starts, the `$` start of a must fact); §4.2.1 and E3D1 go with it |
| (c) ES2 only where C2 finds a FLOW entry at or above the TAINT entry | a run-time check at the C2 offer | ES2 acts only where its premise holds | the FLOW pair must also cover the exit of the TAINT pair (another premise gives other rows); a new lookup per offer; a new proof |

Preferred: (a), with (b) as the fallback when the check counts above 0: it keeps the decided rule and asks only for
the check that B24 already names.

##### 10.3 Proposals for new readers (not in the core rules)

| # | Proposal | What it reads | R0 status |
| --- | --- | --- | --- |
| P-K1 | a backward key rule | a B `ro` row and a B must fact | not applicable: B runs have no `[any-taint]` facts (ap.md) |
| P-K2 | a reversed `ro` across directions (an F `wo` row read in B, or a B `wo` view read in F) | `reverse(wo) = ro` | record views and pair kinds give it (§7.3, DC2); no must reader in either direction; a rule that emits must starts from `ro` entries makes new starts: fails R0.count |
| P-K3 | HZ1 with kinds: leave out `ro` D rows at the hand-off when the key rule fires for them at every caller | the row kind and the instance condition | R0.count holds (fewer rows); results can change as DV-N: the criterion U-RO1 (a) |

### 10.3 §9.2 Project examples (E5, E6, E8, E9)

##### 9.2 Project examples

**E5. OWASP `Test#doSomething`, `String(byte[])` read at the MUST offer** (o1 record §1 and §6.5, VERIFIED for
CURRENT). Caller start `var(7).[any-taint]` N (block 6 of `BenchmarkTest01446#doPost` and 4 more servlets); added fact
`arg(1).[any-taint]/∅` N at `doSomething(request, param)`; entry `arg(1).[any]`.

| Item | CURRENT | NEW |
| --- | --- | --- |
| the must start of the added fact (C2, at the entry) | `arg(1).[any-taint]/∅`; it gives the N reply `ret.[any-taint]` (VERIFIED) | same |
| finer STAR start `arg(1).String#bytes.*/∅` | made by a covered finer added fact (o1 record §6.5) | same; same demand: INFERENCE |
| its row | `arg(1).String#bytes.*/∅ → ret.[any]` D (G-a) | `arg(1).String#bytes.*/∅ → ret.[ro-any]` D: `new String(bytes)` reads only elements (prototype census ro{11}, MEASURED) |
| replies at the offer | N `ret.[any-taint]` + D `ret.[any]` by overlap | N only: the produced fact (K3: `String#bytes ∉ ∅`) is subsumed (SB2) |
| D witness, `TARGET => var(7).MAY`, G-c rows | made in each run pair; period 2 to the run limit 11 | not made (INFERENCE) |
| prototype step 1 (MEASURED) | — | ends at run 7 (2 of 2 launches); SARIF equal (2,633); 50 routes lost, allowed (U-RO1 (a)) |

**E6. Must-record normalization at O1 step 3.** The saved FLOW must records of `doSomething` have
`fromExcl = toExcl = ∅` (census, MEASURED: all on OWASP, 68 % on Stirling-PDF, 61 % on Conductor).

| Proposal | Record | Caller at the non-ZERO premise `var(7).[any-taint]` |
| --- | --- | --- |
| CURRENT | N, persisted (R1), not handed off | N reply + D reply; SA1 does not act (D2) |
| N0 | same; `mustRec_iff_ro`: record ⇔ `src.* → dst.[ro-any]` | the key rule replaces the D reply where the row is `ro` and the added fact covers its premise instance; the record result covers the produced fact |
| N2 | D row `src.* → dst.[ro-any]`, handed off, not persisted | §8.6 failures |

**E8. `rootMayRenewal`** (`AcyclicTerminationBaselineTest`): producer `local0.f.[any-taint]`; calls
`local1 = choose(local0);` and `local2 = choose(local1);`, entry `arg0.[any]`; sink on `local2.[any]`. In the test IR
`tmp = x.f.g;` is one statement; `choose` returns `tmp` from the read branch or from the write branch.

| Statement | Fact before | CURRENT | NEW |
| --- | --- | --- | --- |
| `tmp = x.f.g;` (read branch) | `x.*/∅` N, the STAR start `arg0.*/∅` | `tmp.[any]` D; row `arg0.*/∅ → ret.[any]` D | `tmp.[ro-any]`; row `arg0.*/∅ → ret.[ro-any]` D |
| `tmp.f = x;` (write branch) | `x.*/∅` N, the STAR start `arg0.*/∅` | `tmp.f.*/∅` N; row `arg0.*/∅ → ret.f.*/∅` N | same |
| `tmp = x.f.g;` (read branch) | `x.f.*/∅` N, the STAR start `arg0.f.*/∅` (first field below the entry, made at call 1) | `tmp.[any]` D; row `arg0.f.*/∅ → ret.[any]` D | `tmp.[ro-any]`; row `arg0.f.*/∅ → ret.[ro-any]` D |
| `local1 = choose(local0);` | added fact `local0.f.[any-taint]/∅` N, at `arg0.f` (below the entry); the rows above | `local1.[any]` D from `arg0.*` (overlap) and from `arg0.f.*` | from `arg0.*`: `local1.[rw-any]` D stays (K5); from `arg0.f.*`: produced `local1.[any-taint]/∅` N (DV-N1) |
| `local2 = choose(local1);` | added fact `local1.[any-taint]/∅` N at `arg0`; the rows above | `local2.[any-taint]/∅` N (the must start `arg0.[any-taint]/∅`) + `local2.[any]` D from both `[any]` rows | `local2.[any-taint]/∅` N only: both produced facts subsumed (SB1, SB2) |
| end run | — | 9 (MEASURED) | prototype 7 (MEASURED, no instance condition); NEW unknown (B3) |

**E9. O1 fixture `arrayLoopDoSome2`** (census, MEASURED on the prototype: 9 D replies per forward run). Callee
`doSome2(p, k)` (`InsideCaseCycleSample.java`, branch `proto/o1-bbfixture-20261201`); the census gives the rows, the
statement of each row is read from the fixture source (INFERENCE); field limits 1, 1, 2, … per run (`FixedLimits`).

| Statement | Fact before | CURRENT | NEW | Ref |
| --- | --- | --- | --- | --- |
| `ret = inner(t2);` | `t2.*/∅` N in the STAR start `arg(0).b.*/∅` (`t2` holds `p.b`); `inner` row `x.*/∅ → ret.[ro-any]` D | row `arg(0).b.*/∅ → ret.[any]` D | row `arg(0).b.*/∅ → ret.[ro-any]` D | CA1 |
| `bar = doSome2(param, k);` | added fact `arg(0).[any-taint]` N, above `arg(0).b`; the row above | D reply `bar.[any]` | the produced `bar.[any-taint]/∅` N if `b` is not excluded (K3); subsumed if the must start `arg(0).b.[any-taint]` or `arg(0).[any-taint]` of the same demand covers it (the census has the row of `arg(0).b.[any-taint]`, VERIFIED; same demand INFERENCE) | K3 |
| `r.a = p;` `// field limit 1` | `p.b.b.*/∅` N in the STAR start `arg(0).b.b.*/∅` | `r.a.b.b.*` cut to `r.a.[any]` D; row `arg(0).b.b.*/∅ → ret.a.[any]` D | `r.a.[wo-any]`; row `arg(0).b.b.*/∅ → ret.a.[wo-any]` D | CT1 |
| `r.a = p;` `// field limit 2` | `p.b.b.*/∅` N in the STAR start `arg(0).b.b.*/∅` | `r.a.b.b.*` cut to `r.a.b.[any]` D; row `arg(0).b.b.*/∅ → ret.a.b.[any]` D | `r.a.b.[wo-any]`; row `arg(0).b.b.*/∅ → ret.a.b.[wo-any]` D | CT1 |
| `r.b = t;` `// field limit 1` | `t.b.*/∅` N in the STAR start `arg(0).b.b.*/∅` (`t` holds `p.b`) | `r.b.b.*` cut to `r.b.[any]` D; row `arg(0).b.b.*/∅ → ret.b.[any]` D | `r.b.[wo-any]`; row `arg(0).b.b.*/∅ → ret.b.[wo-any]` D | CT1 |
| `r.a = p;` `// field limit 1` | `p.b.[any-taint]/∅` N in the must start `arg(0).b.[any-taint]/∅` | `r.a.b.[any-taint]/∅` cut to `r.a.[any]` D; row `arg(0).b.[any-taint]/∅ → ret.a.[any]` D | `r.a.[rw-any]` D | CT7 |
| end | — | POLICY run 13 | POLICY run 13 (prototype MEASURED; NEW INFERENCE) | — |

### 10.4 §8.6 Must-record normalization (with the N2 proposal)

##### 8.6 Must-record normalization (U-K3 (a): N0)

Blurb: N2 is a user proposal: normalize `x.[any-taint] → y.[any-taint]` FLOW to `x.* → y.[ro-any]`.

```
MustRec(fromExcl, toExcl, conn) ⇔ ro from Inst(fromExcl) to Inst(toExcl)          -- mustRec_iff_ro
MustRec(∅, ∅, conn) ⇔ the row src.*/∅ → dst.[ro-any]                               -- normalized_record_key
```

| Proposal | Record layer and hand-off | Effect | R0 |
| --- | --- | --- | --- |
| N0 (DECIDED, U-K3 (a)) | N record, persisted by R1, not handed off (as now) | none; the theorem is the meaning of the record; its B view is `wo` (RV1); a saved record result at the caller covers a produced fact by `subsumes` like any N result | exact |
| N2 (user proposal, not adopted) | stored as `x.* → y.[ro-any]`; it is D, so F77 hands it off; R1 does not persist it; C2 emits a STAR start instead of a must start | no must starts for FLOW must added facts | fails: N2a-N2e |

| # | N2 failure | Vector |
| --- | --- | --- |
| N2a | `toExcl ≠ ∅`: at `y.g = c;` the must-start fact `y.[any-taint]/∅` N gives `y.[any-taint]/{g}` N (record `x.[any-taint]/∅ → ret.[any-taint]/{g}` N); the STAR-start fact `y.[ro-any]` gives `y.[rw-any]` (TR7); N2 stores `x.*/∅ → ret.[rw-any]` D: N → D | `n2_loses_normal_exclusion` |
| N2b | two derivations at `ret`: `x.*/∅ → ret.[ro-any]` D and `x.*/∅ → ret.[rw-any]` D; the join is `x.*/∅ → ret.[rw-any]` D; CURRENT has the N record of the `ro` derivation | `n2_join_loses_disjunction` |
| N2c | `y = x.g;` (E12 `m2`) with the added fact `a.[any-taint]/{g}`: the STAR-start fact `x.*/∅` N gives `y.[ro-any]` and a D reply; the must-start fact `x.[any-taint]/{g}` N gives none | `n2_star_run_extra_fact` |
| N2d | the normalized row is D: new demand rows at the hand-off | (layer law) |
| N2e | R1 keeps N singleton records; the D row is not kept: SA1 loses its saved cover | (R1) |

### 10.5 §4 NF1 table (round 25-26 form)

| # | What the FLOW form did | NEW | Status |
| --- | --- | --- | --- |
| NF1a | its locations | the primary has the same locations (the FLOW form is the primary with mark `*`, `:78`), so the C2 contract holds | VERIFIED (code read) |
| NF1b | Role 2: N FLOW records of a static D actual in backward run 2 (U-K16 TW6, history §9) | the C2 static carry with the mark `*` gives the FLOW start (SC1, §7.4) | MEASURED: E19, E20 |
| NF1c | Role 1: an N result for an N actual below the entry at the same call (U-K16 cells C5, C6, C12, history §9) | the D result of the primary; an N result when a deeper demand of a later run gives an EXACT or MUST start | MEASURED: no report change on `TwinProbeTest` (96 cases), OWASP, Conductor, Stirling to run 5; INFERENCE in general |
| NF1d | NZ4 input: the twin rows at a TAINT `$` exit (NZE6) | none at TAINT exits; the FLOW `$` exits of the static carry stay an input (SC-C3) | INFERENCE |
| NF1e | LJ4: the FLOW row of the twin removes TAINT `[any]` leaves that it covers (§6) | LJ4 acts only where a FLOW start of the same path runs (a FLOW pair, the static carry) | G1 (§7.4): a Stirling run-7 storm in 3 of 13 twin-off launches against 0 of 13 twin-on (a weak link); fixed later (round 26) |
| NF1f | PO-E2-4: "a TAINT STAR start has its FLOW form" (ES2) | the discharge goes | U-K24 (§10.2) |

### 10.6 §4.2 PO-E2-4 (the discharge by the FLOW form)

| PO-E2-4 | FLOW side: for every TAINT `[ro-any]` pair there is a FLOW pair at the entry path or above, or a FLOW summary record, for the same flow. By the premise of the producer row: a TAINT STAR start has its FLOW form (`emitAdmissions` `RestrictedInitialPolicy.kt:77-79`, VERIFIED), and a step that does not read the mark gives the TAINT fact and its FLOW form the same path and tail (INFERENCE per §1-§3 row; induction over calls); a must start gives no TAINT `ro` pair (the FLOW STAR N row of the callee gives an N must leaf at the same path through K12, and HZ1 drops the D leaf: `crossLayerRemaining` `CrossLayerCover.kt`, VERIFIED; the K12 step INFERENCE); the run-1 static start S1 has the FLOW STAR entry of W3 in run 2 (ASSUMED: W3 comes with S1); a TAINT `$` start gives no `ro` leaf (INFERENCE) | INFERENCE | a Lean simulation of a TAINT fact and its FLOW form (step machine); a proto-branch check at the hand-off: count the TAINT `[ro-any]` pairs that have no FLOW pair at or above the entry and no FLOW record (expect 0) |

### 10.7 §5.1 Requirements for the NZ fix (round 25-26 form)

###### Requirements for the NZ fix

The fix changes the NZ steps, not the statement rules of §1-§3 (user).

| # | Requirement | Why |
| --- | --- | --- |
| NZ-R1 | no FLOW D STAR fact in a restricted run: NZ4 does not turn a `$` cut from a may region into `*` | TR3c, BR7c, DS8, DS15 and K.2 verdict 1 stay as decided (NZE6a). NF1 removes the input at the twin rows; the static carry rows stay an input (SC-C3) |
| NZ-R2 | the NZ1 re-key keeps a decided kind only where it holds on `Inst(∅)`: it neither makes a `wo` false (NZE5) nor needs a statement rule to change | met by LX (U-K15): NZ1 keeps every kind, and a `wo` that would be false on `Inst(∅)` is already `rw` where the exclusion was lost (at a call CA19; at a cut CT6x, CT8x, U-K23). CT6, CT8 keep `wo` for `$/∅` |
| NZ-R3 | R0: one row in, one row out at the same position, unless the user accepts a shape change | the C2 effect at the next call (NZE6c, B21) |

### 10.8 §12 B26 (U-K6 (b), not adopted)

| B26 | U-K6 (b): do the acyclic baselines end with the key rule and without SA? | run `AcyclicTerminationBaselineTest` on the proto branch with the key rule on and SA off |

### 10.9 Text moved out of the spec (round 28, 4 Dec 2026)

Blurb: round 28 answered U-K24 and U-K25 (§3). The blocks below are the spec text before round 28, word for word.

#### Spec §10.1 U-K24 and §10.2 U-K25 (round 27 form)

##### 10.1 U-K24. ES2 without the FLOW form (§4.2)

Blurb: ES2 gives a TAINT `[ro-any]` entry only the `$` start at or above it, and none below it: the FLOW side serves
the value flow below the entry (E2-S2). PO-E2-4 was discharged by the FLOW form: "a TAINT STAR start has its FLOW
form". NF1 removes the FLOW form, so this discharge goes. The question: does ES2 stay, and on which proof?

```
// producer, F run k-1: the TAINT pair (x.*(markT)/∅, …) at m gives the start x.*(markT)/∅ D
m(x):
  ret = x.f;        // row x.*(markT)/∅ → ret.[ro-any](markT) D (TR3) → B pair (ret.[ro-any](markT), x.*(markT)/∅)
  return ret;       // CURRENT: also the FLOW form x.*/∅ N → row x.*/∅ → ret.[ro-any] D → FLOW pair (ret.[ro-any], x.*/∅)
// consumer, B run k:
k(a):
  r = m(a);         // the B added fact r.g.*(markT)/∅ D: below the entry ret (ES2f)
  sink(r.g);
```

Values: `a.f = o2`, `o2.g = v` (`v` has `markT`) → `r = o2`, the sink reads `v`.

| Arm | Starts at `m` for `r.g.*(markT)/∅` | The route `a.f.g` → sink |
| --- | --- | --- |
| CURRENT | `ret.g.*(markT)/∅` D, its FLOW form `ret.g.*/∅` N, the companion `ret.$` N | kept |
| ES2 with the FLOW form | none from the TAINT entry; the FLOW pair of the FLOW form gives `ret.$` N (ES1f), its row `ret.*/∅ → x.f.*/∅` N | kept |
| ES2 with NF1, a FLOW pair or a FLOW record of `m` at `ret` or above (for example from the run-1 FLOW start of `m`) | as the line above | kept |
| ES2 with NF1, no FLOW pair and no FLOW record | none | lost: the demand does not reach `a.f.g` |
| NF1 without ES2 | `ret.g.*(markT)/∅` D | kept |

| Option | Rule | For | Against |
| --- | --- | --- | --- |
| (a) keep ES2; discharge PO-E2-4 again without the FLOW form | the FLOW side of a TAINT pair comes from the FLOW start of the same callee: run 1 starts every reached call with a FLOW start, and its D rows cross as FLOW pairs and its N rows as records (F70); a FLOW pair at or above the entry serves a deeper TAINT entry. Then the PO-E2-4 check on a proto branch (count the TAINT `[ro-any]` pairs with no FLOW pair at or above the entry and no FLOW record; expect 0) | keeps ES2 and its argument E2-S2; the check is already planned (B24) | the induction over runs is INFERENCE (a FLOW start that is not reached again in a later run leaves only its old records); a count above 0 sends ES2 to (b) |
| (b) withdraw ES2, ES2d included | a TAINT `[ro-any]` entry gives the starts of a `[rw-any](markT)` entry (CURRENT without the FLOW form) | no proof obligation; R0 holds (no start added) | loses the ES2 gain (fewer TAINT starts, the `$` start of a must fact); §4.2.1 and E3D1 go with it |
| (c) ES2 only where C2 finds a FLOW entry at or above the TAINT entry | a run-time check at the C2 offer | ES2 acts only where its premise holds | the FLOW pair must also cover the exit of the TAINT pair (another premise gives other rows); a new lookup per offer; a new proof |

Preferred: (a), with (b) as the fallback when the check counts above 0.

##### 10.2 U-K25. NZ4 at the static carry rows (§5.1, §7.4)

Blurb: NZ-R1 asks for no FLOW D STAR fact in a restricted run; TR3c, BR7c, DS8, DS15, K.2 verdict 1 and DV-N3 rely on
it. NF1 removes the NZ4 input at the FLOW-form rows (NF1d). The static carry keeps one (SC-C3): a FLOW `$` start of run
2 has the carry exit `S.p.$` (SC2); an `[any]` conclusion at `S.p` is restricted to `S.p.$` D (NZ3f), and NZ4 makes it
`S.p.*/∅` D. CURRENT has this input for a FLOW `$` static fact; SC1 adds it for a `$(markT)` fact (SC1b).

```
// B run 2; the static fact S.p.$ (mark *) at the call n() gives the start S.p.$ N and the carry pair (S.p.$, S.p.$)
n():
  S.p = wrap(S.p);  // rule: CopyAllMarks(arg(0) → result.<any>): the B row S.p.$ → S.p.[rw-any] D (BR9)
// restricted at the exit S.p.$: S.p.$ D (NZ3f); NZ4: S.p.*/∅ D, a FLOW D STAR fact that claims identity
// a B read below it before the call, e.g. S.p.g = v; (BR7c): v.[ro-any], false when wrap returns another object
```

The shape is INFERENCE, not traced (B14).

| Option | Rule | For | Against |
| --- | --- | --- | --- |
| (a) NZ4 gives `[rw-any]` D | a FLOW `$` made by a restriction becomes `[rw-any]` D, not `*/∅` D | NZ-R1 holds everywhere; one row in, one row out (NZ-R3) | a shape change at the next call: an `[any]` D added fact gives C2 starts that a STAR D fact does not (NZE6c, B21) |
| (b) a read below a FLOW D STAR fact of a restricted run is `rw` (TR3c, BR7c) | NZ4 stays; the reads below its output claim nothing | no engine shape change; exact by the vector `nz4_read_not_ro`; by K.2 no other site makes such a fact | changes two VERIFIED rows of §1 and the K.2 claim of the FLOW D STAR fact |

Preferred: (b): it changes only kinds, and the key rule never fires on these rows.

#### Spec rows PO-E2-4 (§4.2), SC-C3 (§7.4) and NZ-R1 (§5.1) (round 27 form)

| PO-E2-4 | FLOW side: for every TAINT `[ro-any]` pair there is a FLOW pair at the entry path or above, or a FLOW summary record, for the same flow. A must start gives no TAINT `ro` pair (the FLOW STAR N row of the callee gives an N must leaf at the same path through K12, and HZ1 drops the D leaf: `crossLayerRemaining` `CrossLayerCover.kt`, VERIFIED; the K12 step INFERENCE); the run-1 static start S1 has the FLOW STAR entry of W3 in run 2 (ASSUMED); a TAINT `$` start gives no `ro` leaf (INFERENCE). A TAINT STAR start: OPEN without the FLOW form | OPEN (U-K24) | U-K24 (a): the FLOW start of the same callee, and a proto-branch check at the hand-off: count the TAINT `[ro-any]` pairs that have no FLOW pair at or above the entry and no FLOW record (expect 0) |

| NZ-R1 | no FLOW D STAR fact in a restricted run: NZ4 does not turn a `$` cut from a may region into `*` | TR3c, BR7c, DS8, DS15 and K.2 verdict 1 rely on it (NZE6a). Met at the FLOW-form rows by NF1; OPEN at the static carry rows (SC-C3, U-K25) |

| SC-C3 | NZ4 at the carry rows | SC1b makes a FLOW `$` start with the FLOW `$` exit `S.p.$` (SC2): an `[any]` conclusion at `S.p` becomes `$` (NZ3f) and then `*` (NZ4). CURRENT has the same input for a FLOW `$` static fact; SC1b adds the `$(markT)` facts | INFERENCE; open: U-K25 |

### 10.10 Text moved out of the spec (round 30, 4 Dec 2026)

Blurb: round 30 answered U-K26 with (d) (§3). The blocks below are the spec text before round 30, word for word.

#### Spec §10.1 U-K26 (round 29 form)

##### 10.1 U-K26. A TAINT `[ro-any]` pair without a FLOW cover (§4.2.2)

Blurb: ES2 stays (round 28). Without the FLOW form PO-E2-4 holds for every TAINT pair with a FLOW cover (§4.2.2). A
TAINT-only edge with the same mark can make a TAINT `[any]` pair with no FLOW entry at or above it. A STAR added fact at
that entry then gets a TAINT STAR start and no FLOW start, and the `ro` pairs of that start have no cover: ES2 loses
their route (E2V1, §4.2.2). The question: how does ES2 meet these pairs? Round 29 adds EA1 (§4.4), which gives that
added fact a FLOW start from the FLOW entry below it; the question is now whether (a1) is still needed.

The example is E2V1 (§4.2.2): the route `a.h.q` → `r.f.q` is lost with ES2 as written, and kept with (a1) and with EA1.

| Option | Rule | For | Against |
| --- | --- | --- | --- |
| (a1) ES2 reads a covered `ro` | for a TAINT entry the C2 entry index (PD5) joins `ro` only from a TAINT `[ro-any]` pair with a cover in the same store (a FLOW pair at or above its entry whose exit covers its exit); an uncovered `[ro-any]` pair joins as `rw`. The pair kind stays `ro`; only the C2 join changes, and `entryKind` is already a payload (no new field) | PO-E2-4 holds by PO4-4 and PO4-5 (VERIFIED code steps) for every pair that ES2 reads; E2V1 gets the CURRENT starts; PO-E2-8 and E3D1 get their FLOW pair by construction; R0 holds (no start beyond CURRENT) | one look-up per TAINT `[ro-any]` pair when the store is built (the FLOW entries at the prefixes of the entry path, `byEntry`, then the exit check); a pair that only a FLOW record covers gets the CURRENT starts |
| (b) withdraw ES2 | a TAINT `[ro-any]` entry gives the starts of a `[rw-any](markT)` entry | no proof obligation | loses the ES2 gain everywhere; the user kept ES2 (round 28) |
| (c) keep ES2 as written | — | no change | E2V1 loses a route, and no other route of the same source/sink pair is shown; PO-E2-4 stays false there |
| (d) EA1 alone (§4.4, round 29) | no ES2 change: the TAINT STAR added fact at the uncovered TAINT entry gets the FLOW start at its own path from the FLOW entry below (EA1), which covers the TAINT start (§4.2.2) | removes the break at its cause; E2V1 kept (MEASURED, proto, without ES1); no extra look-up; EA1 is needed anyway for the CURRENT loss EAE1 | the general claim (a FLOW entry below every uncovered TAINT entry with an `ro` consumer leaf) is INFERENCE (§4.2.2); EA1 with ES1 is not traced (B28) |

Preferred: (d), with (a1) as a fallback if B28 or the EA1 gate (B27) finds a TAINT `ro` pair that EA1 does not cover.
B24 sizes E2V1 on a proto branch.

#### Spec §4.2.2, the E2V1 arm row of (a1) (round 28-29 form)

| Arm | Starts at `m` in F run k+1 for `a.h.q` | The route `a.h.q` → `r.f.q` |
| --- | --- | --- |
| NF1 with ES2 and U-K26 (a1) | the TAINT pair has no cover, so C2 reads it as `rw`: as "NF1 without ES2" | kept |

### 10.11 Text moved out of the spec (round 31, 5 Dec 2026)

Blurb: round 31 compacted the spec (§3). The blocks below are the spec text before round 31, word for word.

#### Spec §4 intro and `emitNEW` (round 29-30 form)

Blurb: C2 meets an added fact with a demand entry of the callee and gives the start (ap.md §6.3,
`RestrictedInitialPolicy.emit` `:15-64`, `emitAdmissions` `:73-87`). Only the added fact, the demand entry and its `entryKind` (§7.3, PD5) matter. An
`[any]` demand entry has a kind, the pair kind (§7.3). C2 reads `forget` of the added fact. It reads `forget` of the
entry too, except at an `[ro-any]` entry: there it reads `entryKind` and gives the start of a STAR entry (ES2 for a
TAINT entry, §4.2; ES1 for a FLOW entry, §4.1). At a `[wo-any]` entry it drops the `$` companion below the entry (ES3,
§4.3). The tables below show all three; **bold** marks a changed start. The starts grow with the entry kind (EM1,
below). C2 gives no FLOW form (NF1, below); the run-2 static carry gives the FLOW start of a static value instead (SC,
§7.4). A STAR added fact strictly above an entry gets the start at its own path (EA1, §4.4); it reads no kind, and the
intersection admits it (IA1-IA4, §5.2).

No F/B split: `emit` is one function for both directions. It reads the direction only in `legalInitial` (`:147`): a B run
has no `[any-taint]` start. A B run has no must added fact either, so the MUST rows are F only by their input; every other
cell is the same in F and B. An entry with a kind exists in F runs (from a B row) and in B runs (from an F row).

```
entryKind(x.p.[any](mark)) := ⊔ pairKind of the pairs with this entry pattern          -- PD5; the C2 index keeps it

emitNEW(entry, added) :=                                       -- the first case that applies
  -- EA1, §4.4: a STAR added fact strictly above the entry; every entry tail except [any-taint], every entryKind
  x.q.*(boundMark)/∅                                               if added = x.q.*/excl, q a strict prefix of p,
                                                                     excl admits first(p after q), markSub(entry mark, added mark)
  -- ES2, §4.2: a TAINT [ro-any] entry
  emitCURRENT(x.p.*(markT)/∅, forget(added)) = x.p.$(boundMark)   if entry = x.p.[ro-any](markT), entryKind = ro,
                                                                     added at or above x.p
  none                                                             if entry = x.p.[ro-any](markT), entryKind = ro,
                                                                     added below x.p
  -- ES1, §4.1: a FLOW [ro-any] entry
  emitCURRENT(x.p.*/∅, forget(added)) = x.p.$                      if entry = x.p.[ro-any], entryKind = ro,
                                                                     added at or above x.p
  x.p.$ N (the CURRENT companion only)                             if entry = x.p.[ro-any], entryKind = ro,
                                                                     added below x.p
  -- ES3, §4.3: a [wo-any] entry, either mark; [rw-any] keeps the companion (EM1)
  emitAdmissionsCURRENT(forget(entry), added) − { x.p.$ N }        if entry = x.p.[wo-any](mark), entryKind = wo,
                                                                     added below x.p
  -- every other case: [wo-any] at or above, [rw-any], a mixed entryKind (rw), x.p.*, x.p.$
  emitCURRENT(forget(entry), forget(added))                        otherwise          -- emission_forget; DK1-DK4
```

#### Spec §4 the DK table, EM1 and the C2 contract paragraph (round 29-30 form)

Where the kind of a demand entry changes the start (the cells of ES1, ES2 and ES3 above):

| # | Could the entry kind … | `x.[ro-any]` (FLOW) | `x.[ro-any](markT)` (TAINT) | `x.[wo-any]` (either mark) | `x.[rw-any]` (either mark) | Why | Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| DK1 | remove a start | below the entry: the STAR start at the first field end goes; the companion `x.$` N stays (ES1f) | below the entry: every start goes (ES2f) | below the entry: the companion `x.$` N goes; the start at the first field end stays (ES3) | no: the companion stays (EM1) | a start can go when the starts that stay still serve every flow of the added fact inside the entry (the C2 contract, ap.md §6.3 C2), so no route of the added fact is lost (serve every route). The kind alone never says that a location is not connected (every kind holds when every location is connected). `ro`: the root start at the entry serves the moved region (INV-M, ES-S3); for TAINT the FLOW pair serves the value flow (E2-S2, PO-E2-4, PO-E2-8; §4.2.2 with EA1) and the events that only a TAINT fact meets have their own demand edges (E2-S3, PO-E2-6). `wo`: the start at the first field end covers the added fact (E3-S1) and the companion never stands alone (E3-S2). `rw`: CURRENT; E3-S1 and E3-S2 alone would allow dropping the companion, but the starts must grow with the kind (EM1) | `every_kind_allows_full_conn`; `dollar_serves_moved` |
| DK2 | give a narrower start (`x.$` for `x.*/∅` or for a must start; `x.*/{g}`; `x.f.*/∅`) | `x.$` N: yes (ES1b-ES1e); the others: no | `x.$(markT)`: yes (ES2b-ES2e); the others: no | no | no | as DK1 for the locations that the narrower start leaves out; a `$` start leaves out no location of a moved region (ES-S3, PO-E2-3) | `every_kind_allows_full_conn`; `dollar_serves_moved` |
| DK3 | give a wider or another start | no | no | no | no | a new start (R0); ES1 and ES2 give the start of a STAR entry, which CURRENT already gives; ES3 gives a subset of the CURRENT starts | — |
| DK4 | give the start facts a kind | no | no | no | no | a start fact is its own premise (identity, S1); the pair kind is a claim about the producer flows, not about the start | `start_identity` |

Monotone in the entry kind (EM1). The kind lattice is
`ro, wo < rw` (K.4). For every added fact and position, the starts of an `[rw-any]` entry cover the starts of the
`[ro-any]` and the `[wo-any]` entry at the same pattern: every location of each `ro` or `wo` start lies inside an `rw`
start. So a pattern whose pairs join to `rw` (PD5) serves each pair, and a kind change `ro → rw` or `wo → rw` only adds
starts (no start is taken back).

```
covers(S₁, S₂) :⇔ ∀ s ∈ S₂, ∀ location l of s, ∃ s' ∈ S₁ with l inside s'              -- locations only; the layer may be D
EM1: covers(starts(rw), starts(ro) ∪ starts(wo))       for every added fact and position, either mark
```

| Position | Mark | `ro` starts | `wo` starts | `rw` starts | EM1 |
| --- | --- | --- | --- | --- | --- |
| at or above | `*` | `x.p.$` N (ES1) | `x.p.*/∅` or the must start | same as `wo` | holds: `x.p.*/∅` and a must start contain the location `x.p` |
| at or above | `markT` | `x.p.$(markT)` (ES2) | `x.p.*(markT)/∅` D (NF1), or the must start | same as `wo` | holds, as above |
| below | `*` | the companion `x.p.$` N (ES1f) | `x.p.f.*/∅` (ES3a) | `x.p.f.*/∅` and the companion `x.p.$` N | holds: the `rw` starts keep the companion; without it `x.p.f.*/∅` would not contain the location `x.p` |
| below | `markT` | none (ES2f) | `x.p.f.*(markT)/∅` D (ES3b, NF1) | the same and the companion `x.p.$` N | holds |
| `$` added fact, or a `*`/`$` entry | either | CURRENT | CURRENT | CURRENT | holds: the kind is not read |
| above, a STAR added fact at `x` (EA1) | either | `x.*(boundMark)/∅` | the same | the same | holds: the kind is not read |

EM1 is VERIFIED on the
cells of this section (a finite check); it is not a Lean theorem.

The C2 contract (ap.md §6.3 C2) asks for a premise that COVERS each common location. The `$` start does not cover the
locations below `x.p`; it serves them through object identity (NZ1 re-keys its rows to `x.p.*/∅`). CURRENT already relies
on this at a STAR entry (`:37`, ap.md "an EXACT/FLOW/NORMAL identity at the demand prefix"). ES1 and ES2 rely on it at an
`ro` entry (ES-S3), and ES2f relies on the FLOW pair (E2-S2). ES3 keeps the literal cover (E3-S1). ap.md §6.3 C2 states
only the literal cover (B25).

#### Spec §4.1 `entryKind` and `emitES1` (round 29-30 form)

```
entryKind(entryPattern) := ⊔ pairKind of the pairs with this entry pattern (PD5)    -- one C2 start serves them all

emitES1(entry, added) :=
  emitCURRENT(x.p.*/∅, added)                     if entryKind = ro, mark *, added at or above x.p   -- x.p.$
  x.p.$ N (the CURRENT companion, no primary)     if entryKind = ro, mark *, added below x.p
  emitCURRENT(forget(entry), added)               otherwise: wo, rw, a concrete mark (ES2)
```

#### Spec §4.1 the ES1 cell table (round 29-30 form)

Cells, mark `*` (CURRENT start → ES1 start):

| # | Added fact | Entry | CURRENT start | ES1 start | Label |
| --- | --- | --- | --- | --- | --- |
| ES1a | `a.$` | `x.[ro-any]` | `x.$` | `x.$` | CURRENT |
| ES1b | `a.*/excl`, N or D | `x.[ro-any]` | `x.*/∅` N | `x.$` N | CHANGED start |
| ES1c | `a.[ro-any]`, `a.[wo-any]`, `a.[rw-any]` D | `x.[ro-any]` | `x.*/∅` N | `x.$` N | CHANGED start |
| ES1d | `a.[any-taint]/excl` N (F) | `x.[ro-any]` | the must start `x.[any-taint]/excl` | `x.$` N, as at a STAR entry | CHANGED start; the must added fact reads the STAR rows that NZ1 makes (K12, CURRENT) |
| ES1e | above: `a.[any]` or `a.[any-taint]/excl` at `x` that admits `p` | `x.p.[ro-any]` | `x.p.*/∅`; for a must fact the must start `x.p.[any-taint]/∅` | `x.p.$` N | CHANGED start |
| ES1f | below: an added fact at `x.p.f.q` | `x.p.[ro-any]` | `x.p.f.*/∅` (or `x.p.f.$`) and the companion `x.p.$` N | the companion `x.p.$` N only | CHANGED start; a STAR entry gives a run-2 STAR start below and none later (`:43`); ES1 keeps the `$` start |
| ES1g | every added fact | `x.[wo-any]`, `x.[rw-any]`, or a pattern whose `entryKind` is not `ro` | CURRENT (below a `[wo-any]` entry: ES3) | CURRENT (below a `[wo-any]` entry: ES3) | `wo` and `rw` claim no moved region |

#### Spec §4.2 blurb, status and `emitES2` (round 29-30 form)

Blurb: an `[ro-any]` producer leaf only read the entry region and missed no write, so a TAINT demand needs only the `$`
start; a flow below the entry has its own FLOW demand or FLOW summary record (E2-S1-E2-S3). ES2 gives a TAINT
`[ro-any]` entry one start, the `$` start at the entry, and only for an added fact that covers the entry root. The
FLOW side serves the value flow below the entry. The rule holds in both directions (a B producer and an F consumer are
the same with the names swapped, K.3).

Status: ES2 stays (user, round 28). Without the FLOW form PO-E2-4 holds for every TAINT pair with a FLOW cover (§4.2.2,
INFERENCE), and fails for a TAINT pair that a TAINT-only edge makes (E2V1). EA1 (§4.4, round 29) gives that pair's
consumer start its FLOW cover, from the same added fact (§4.2.2; MEASURED on E2V1, proto); ES2 takes no extra
condition (U-K26 (d), round 30). The CURRENT starts in the cells below include the FLOW form `….*/∅` N; with NF1 it goes.

```
emitES2(entry = x.p.[ro-any](markT), added) :=                    -- entryKind = ro (the join of the pairs, PD5)
  emitCURRENT(x.p.*(markT)/∅, added)    if added is at or above x.p   -- the start of a TAINT STAR entry: x.p.$(boundMark) (step 1)
  none                                  if added is below x.p        -- no root to cover (step 2)
emitES2(entry, added) := emitCURRENT(forget(entry), added)   otherwise (wo, rw, mark *: ES1)
```

#### Spec §4.2 the ES2 cell table (round 29-30 form)

Cells, entry `x.p.[ro-any](markT)` (CURRENT start → ES2 start):

| # | Added fact | Position | CURRENT start | ES2 start | Label |
| --- | --- | --- | --- | --- | --- |
| ES2a | `a.$(markT)` | at | `x.p.$(markT)`, the layer of the added fact | same | CURRENT |
| ES2b | `a.*(markT)/excl` | at | `x.p.*(markT)/∅` D and its FLOW form `x.p.*/∅` N | `x.p.$(markT)`, the layer of the added fact (`admissionLayer`) | CHANGED start |
| ES2c | `a.[ro-any](markT)`, `a.[wo-any](markT)`, `a.[rw-any](markT)` D | at | `x.p.*(markT)/∅` D and `x.p.*/∅` N | `x.p.$(markT)` D (`admissionLayer`: an `[any]` added fact that gives a `$` start is D) | CHANGED start |
| ES2d | `a.[any-taint](markT)/excl` (F) | at, or above and admits `p` | the must start `x.p.[any-taint](markT)/excl` (above: `/∅`) | `x.p.$(markT)`, the layer of the added fact; the must result below the target comes from the FLOW pair (§4.2.1, PO-E2-8) | CHANGED start |
| ES2e | `a.[any](markT)` D | above, admits `p` | `x.p.*(markT)/∅` D and `x.p.*/∅` N | `x.p.$(markT)` D | CHANGED start |
| ES2f | any TAINT added fact (e.g. `a.*(markT)/excl` at `x.p.g`) | below | `x.p.g.*(markT)/∅` D (or `x.p.g.$(markT)`), its FLOW form `x.p.g.*/∅` N and the companion `x.p.$` N | none | CHANGED start; the FLOW pair gives the same added fact its FLOW start (E2-S2) |
| ES2g | any | any | the entry `x.p.[wo-any](markT)` or `x.p.[rw-any](markT)`, or `entryKind ≠ ro` | CURRENT; below a `[wo-any](markT)` entry ES3 drops the companion | — |

#### Spec §4.2.2 blurb (round 29-30 form)

Blurb: the FLOW form gave each TAINT STAR start a FLOW start with the same locations, so PO-E2-4 held at once. NF1
removes it. This section derives PO-E2-4 by induction over the runs, from the run-1 policy starts: a TAINT start that
comes from a covered TAINT pair has a FLOW start that covers it, and its pairs are covered again. The induction breaks
where a TAINT-only edge makes a TAINT `[any]` leaf with no FLOW leaf at or above it (E2V1). EA1 (§4.4) removes the
break (U-K26 (d), round 30).

#### Spec §4.2.2 "Where the induction breaks" and "EA1 removes this break" (round 29-30 form)

Where the induction breaks: a TAINT `[any]` pair P without a cover (the exceptions of PO4-2). The consumer TAINT STAR
start of P is then covered only if the same added fact meets another FLOW entry. A STAR added fact at `e` meets no FLOW
entry strictly below `e`: above an entry only an `[any]` or must added fact gives a start (`RestrictedInitialPolicy.kt:53-61`).
The start is then not covered, and its `ro` leaves have no FLOW pair and no FLOW record. At a CL7 pair the consumer
start passes the same cleaner; this widens its fact at the exit root to `[rw-any]`, which joins its `ro` leaves into
`rw` (INFERENCE). E2V1 uses a TAINT-only edge.

EA1 (§4.4, round 29) removes this break. The STAR added fact at `e` meets the FLOW entry `e'` strictly below `e`
(`markSub(*, markT)`), and EA1 gives it the FLOW start `e.*/∅` N, with the locations of the TAINT start `e.*(markT)/∅`:
covered(T) holds, with F from the same added fact. A TAINT `ro` leaf of T below `e` comes from statement edges (a
TAINT-only edge gives `rw` or `$`, PO4-2, PO4-7), so the FLOW producer start has a FLOW leaf there, and hence a FLOW
entry `e'` below `e` exists (INFERENCE). The consumer pairs of T then have their FLOW cover again (PO4-2). MEASURED on
E2V1 (`proto/flow-twin-20261204` `96a8a7cbb`, NF1 + ES2 + EA1 + IA, without ES1: the route is confirmed).

#### Spec §4.2.2 the E2V1 arm table (round 29-30 form)

| Arm | Starts at `m` in F run k+1 for `a.h.q` | The route `a.h.q` → `r.f.q` |
| --- | --- | --- |
| CURRENT | TAINT `y.h.q.*(markT)/∅` D, its FLOW form `y.h.q.*/∅` N, the companion `y.h.$` N | kept |
| ES2 with the FLOW form (rounds 12-25) | B run k: the FLOW form `ret.*/∅` N gives the FLOW pair (`y.h.[ro-any]`, `ret.*/∅`); F run k+1: the companion `y.h.$` N of that FLOW entry (ES1f) | kept |
| NF1 without ES2 | TAINT `y.h.q.*(markT)/∅` D and the companion `y.h.$` N | kept |
| NF1 with ES2 | none | lost |
| NF1 with ES2 and EA1 (round 29) | B run k: the added fact `r.*(markT)/∅` above the FLOW entry `ret.f` gets the FLOW start `ret.*/∅` N (EA1), whose row gives the FLOW pair (`y.h.[ro-any]`, `ret.*/∅`) (IA4); F run k+1: the companion `y.h.$` N of that FLOW entry (ES1f) | kept (the engine variant: MEASURED, proto `96a8a7cbb`, without ES1) |

#### Spec §4.3 the ES3 cell table (round 29-30 form)

Cells (CURRENT start → ES3 start):

| # | Entry | Added fact | CURRENT starts | ES3 starts | Label |
| --- | --- | --- | --- | --- | --- |
| ES3a | `x.p.[wo-any]` | any added fact at `x.p.f.q` (FLOW or TAINT; a FLOW entry binds mark `*`) | `x.p.f.*/∅` N and the companion `x.p.$` N | `x.p.f.*/∅` N | CHANGED: one start less |
| ES3b | `x.p.[wo-any](markT)` | a TAINT added fact at `x.p.f.q` (mapped to the callee): `*(markT)/excl`, `[any](markT)` D or `[any-taint](markT)/excl` | `x.p.f.*(markT)/∅` D, its FLOW form `x.p.f.*/∅` N and the companion `x.p.$` N | `x.p.f.*(markT)/∅` D (NF1: no FLOW form) | CHANGED: two starts less |
| ES3c | `x.p.[wo-any](markT)` | `$(markT)` at `x.p.f` (the first field below the entry) | `x.p.f.$(markT)` and the companion `x.p.$` N | `x.p.f.$(markT)` | CHANGED: one start less |
| ES3d | `x.p.[wo-any]`, either mark | an added fact at or above `x.p` | CURRENT (no companion: `:80` needs a strictly deeper added fact) | same | CURRENT |
| ES3e | `x.p.[rw-any]`, or a pattern whose `entryKind` is `rw` (e.g. `wo ⊔ ro`) | below | CURRENT, with the companion | same: EM1 | CURRENT |

#### Spec §4.4 blurb and `emitEA1` (round 29-30 form)

Blurb: CURRENT gives a STAR added fact above a demand entry no start. `emit` returns none (`:53-63`). The entry trie
does not even offer the deeper entries: for a STAR or `$` added fact it stops at the added path (`FrozenDemandTrie.kt:129-133`).
A start at the entry would not help either: a STAR caller fact reads only callee premises at or above its path (§2.1,
`satisfies` `Reference.kt:189-191`, CA13). So the flow of the added fact through the entry is lost, and a true route
goes (EAE1). EA1 starts the callee at the path of the added fact, so the caller reads the rows at its own premise. NEW
(user, round 29). The intersection admits this start (IA1-IA4, §5.2). Same in F and B.

```
emitEA1(entry = x.p.tail(markE), added = x.q.*(markA)/excl) :=     -- tail: $, *, [ro-any], [wo-any], [rw-any]; not [any-taint]
  x.q.*(boundMark(markE, markA))/∅    if q is a strict prefix of p, excl admits first(p after q), markSub(markE, markA)
-- layer: admissionLayer (a STAR start with mark * is N; a concrete STAR start is D, DS1); no FLOW form (NF1), no companion
-- entryKind is not read; one start for every entry below the added fact (the start key dedups it)
```

#### Spec §4.4 the EA1 cell table (round 29-30 form)

Cells (CURRENT start → EA1 start). EA1 reads neither `entryKind` nor the entry tail.

| # | Entry | Added fact (mapped to the callee) | CURRENT | EA1 | Label |
| --- | --- | --- | --- | --- | --- |
| EA1a | `x.p.[ro-any]`, `x.p.[wo-any]`, `x.p.[rw-any]` (FLOW) | `x.*/excl`, any mark, `excl` admits `first(p)` | none | `x.*/∅` N | NEW start |
| EA1b | `x.p.[ro-any](markT)`, `[wo-any](markT)`, `[rw-any](markT)` | `x.*(markT)/excl`, `excl` admits `first(p)` | none | `x.*(markT)/∅` D (NF1: no FLOW form) | NEW start |
| EA1c | `x.p.*/demandExcl`, `x.p.$`, either mark | as EA1a, EA1b | none | as EA1a, EA1b | NEW start |
| EA1d | any | `x.*/excl` with `first(p) ∈ excl` | none | none | CURRENT: no common location (as TR2) |
| EA1e | any | `x.$` above `x.p` | none | none | CURRENT: `x.$` holds the root only, no location of `x.p` |
| EA1f | `x.p.[kind](markT)` | `x.*/excl` with the mark `*` | none | none | CURRENT: `markSub(markT, *)` fails |
| EA1g | two entries `x.p`, `x.p'` below one added fact `x.*` | as EA1a | none | one start `x.*/∅` N, bound to the pairs of both entries (IA1, IA3) | NEW start |
| EA1h | an entry at `x` and an entry `x.p` below it | `x.*/excl` | the cell at `x` (§4 matrices) | that cell and `x.*/∅`: the EA1 start covers the start at `x` (`x.$` at an `ro` entry, ES1b) | NEW start; INFERENCE: one start more at an `ro` entry |

#### Spec §4.3 `emitES3` (round 29-30 form)

```
emitES3(entry = x.p.[wo-any](mark), added at x.p.q, q ≠ []) :=          -- entryKind = wo (PD5)
  emitAdmissionsCURRENT(entry, added) − { x.p.$ N }
  = the primary x.p.q₁.*(boundMark)/∅ (q₁ = q up to the first counted field), or x.p.q.$(markT) when the added fact is
    a concrete $ that ends there
```

#### Spec §12 B11 (fixed in round 31: the Lean comments cite the current section numbers)

| B11 | The comments of `AnyKinds.lean` cite round-4 section numbers (`spec §2.6`, `§9`, `§12`, `§13.2`, `§21`, `§22`) | update the comments at the next Lean change; no theorem name changed |

### 10.12 Text moved out of the spec (round 32, 5 Dec 2026)

Blurb: round 32 made CA18 `ro` (§3). The blocks below are the spec text before round 32, word for word.

#### Spec §2.1 `callKind`, the text on `$` caller facts, CA18 (round 31 form)

```
callKind(callerFact, row) :=                       -- row src.*/rowExcl → dst.[rowKind]
  ro  if rowKind = ro and the caller fact covers Inst(rowExcl):
        a.*/callerExcl N at src, callerExcl ⊆ rowExcl                                 (cover_at)
      | a.*/callerExcl N above src, first(src − a) ∉ callerExcl  (record views only)  (cover_above)
      | a.[ro-any] at or above src                                                   (cover_may)
  wo  if rowKind = wo and the caller fact maps Inst(premiseExcl) into Inst(rowExcl):
        a.*/callerExcl N at src, callerExcl ⊆ premiseExcl, rowExcl ⊆ premiseExcl       (into_at)
      | a.*/callerExcl N below src, callerExcl ⊆ premiseExcl  (read only if first ∉ rowExcl)  (into_below)
      | a.[wo-any] below src, or at src with rowExcl = ∅                              (call_wo, cut_keeps_wo)
      | a.$/E of a FLOW $ start, read as a.*/E of the re-keyed start x.*/∅ (premiseExcl = ∅; LX):
        E = ∅ and rowExcl = ∅ at src (into_at), or E = ∅ and first ∉ rowExcl below src (into_below)
      | a.$ of a TAINT $ start (instance Root) at src, or below src with first ∉ rowExcl  (exact_into)
  rw  otherwise
-- an N must added fact: the key rule (§2.3), or the D reply callerDst.[rw-any] (CA12)
```

`a.$/E of a FLOW $ start`: NZ1 re-keys the start `x.$` to `x.*/∅` and keeps the kind, so the fact reads as `a.*/E`; `E ≠ ∅` is a lost exclusion:
`rw` (CA19). `a.$ of a TAINT $ start`: a TAINT `$` start is not re-keyed; the fact holds
the premise root, so its instance is `Root` (as CT6). In a restricted run it reads a STAR row by `overlap` (`satisfies`
`Reference.kt:197-198`). A `$` fact of a STAR start holds one premise location: `rw` (CA17). CA20 is a TAINT `$`
caller fact of a TAINT `$` start.

| # | Dir | Code | Caller fact | Callee row | After: OLD | After: NEW | Why | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| CA18 | F, B | `y = w(x);` | `x.$/∅` N at `a`, a fact of the FLOW `$` start `p.$` | `a.*/∅ → ret.[ro-any]` D (TR1 at `ret = a.f;`) | `y.[any]` D | `y.[rw-any]` | `y` holds `p.f·rest`, not the root (not `ro`); an `ro` row claims no `wo` | CHANGED (`exact_call_not_ro`, `sub_read_not_wo`) |

#### Spec §4.2.2 PO4-6 (round 31 form)

| # | Step | Content | Status |
| --- | --- | --- | --- |
| PO4-6 | `$` exits | a pair whose exit is `$` (a `$` producer start) gives its consumer no `[any]` leaf: at a `$` exit an `[any]` leaf at or above becomes `$`, and a leaf below goes (`meetConclusion`, `restrictConclusionOnly` `Reference.kt:222-260`). A `$` start gives no `ro` leaf | VERIFIED; the `$` start: INFERENCE (§5.1) |

#### Spec §5.1 the NZ1 "Does not occur" note, the NZ1 premise row of the step table, LX (round 31 form)

* NZ1 with an `[ro-any]` leaf: no site makes an `ro` leaf under a `$` premise (a `$` start gives `wo` or `rw`: CT6, CL8,
  CL12; INFERENCE). It would keep `ro` (`ro_inst_widen`).

| Step | CURRENT shape (no kinds) | NEW kind | Examples |
| --- | --- | --- | --- |
| NZ1 premise `x.$` → `x.*/∅` | sound: the rows follow the root object, so they hold for its subtree; the re-key lets the row read caller facts below `x` | the kind is kept; it holds on `Inst(∅)` because LX gives `rw` where an exclusion is lost (CA19; at a cut CT6x). `ro` does not occur | NZE4, NZE5 |

```
NZ1(x.$ → leaf.[kind]) := x.*/∅ → leaf.[kind]
LX: in a FLOW $ start a $/E fact counts as the STAR fact */E of the re-keyed start x.*/∅; an [any] result made from
    it is wo only if no exclusion is lost:
      a call at src (CA15)       E = ∅ and rowExcl = ∅        (into_at)
      a call below src (CA16)    E = ∅ and first ∉ rowExcl    (into_below)
      a cut (CT6, CT8)           E = ∅                        (cut_star_wo)   -- E ≠ ∅: CT6x, CT8x
    otherwise rw (CA19; CT6x, CT8x)
-- a TAINT $ start (ES2: x.p.$(markT)) is not re-keyed (premise.isFlow = mark *, Premise.kt:19): its kinds stay on Root
```

| # | Item | Content |
| --- | --- | --- |
| LX-S1 | soundness | a write below `x` adds the field to `E` (alias writes as in a STAR start, NZE3). A `wo` with `E = ∅` holds on `Inst(∅)` (`cut_star_wo`, `call_wo`); a lost exclusion gives `rw` (`cut_star_exclusion_not_wo`), as for a STAR start |
| LX-S2 | reader | only ES3 reads `wo` (as a pair kind): a kept `wo` lets it drop a companion (NZE4); no result changes |
| LX-S4 | the VERIFIED part | Notation and K.2 still hold: a `$` fact claims the premise root; LX only makes `wo` stricter |
| LX-S5 | FLOW and TAINT `$` facts | a FLOW `$` caller fact takes `into_at`, `into_below` (CA15, CA16); `exact_into` is only for a TAINT `$` start |

### 10.13 Text moved out of the spec (round 35, 6 Dec 2026)

Blurb: round 35 applied X1, X2, X4 (as EE1), X5, X6, X9 and X10 and revised X3, X7 and X8 (§3). The blocks below are
the spec text before round 35, word for word; in the whole §11.2 the headings are one level down.

#### Spec K.2, the row `y.[any-taint]` D (round 34 form)

| `y.[any-taint]` D | FLOW: does not occur (`normalize` makes it `[any]` D, `Reference.kt:376-377`); TAINT: the must shape is kept, but the fact is a may fact: conditional or widened (table MD), and nothing is confirmed from it | MD1-MD7 |

#### Spec §2.2 blurb (round 34 form)

Blurb: a callee row in the D layer is applied with `edgeDemand` (`Summary.kt:150`). A must or `*`-mark `$` fact through
a D edge becomes `[any]` D (LD1: `normalize` `Reference.kt:376-377`; engine `EdgeApplication.kt:90`, `:109-110`, `:118`).

#### Spec §2.2 case table, the row "TAINT D row with a STAR target" (round 34 form)

| TAINT D row with a STAR target (a TAINT STAR start, DS1) | CA14 | restricted: `callKind`, as a FLOW row; run 1: `rw` |

#### Spec §2.2, the row CA14 (round 34 form)

| CA14 | F | `r = w(x);` | `x.[any-taint](markT)/∅` N; or `/{g}` | `a.*(markT)/∅ → ret.*(markT)/∅` D, the row of the TAINT start `a.*(markT)` D | `r.[any](markT)` D (LD1) | restricted: `r.[ro-any]`; with `/{g}`: `r.[rw-any]`; run 1: `r.[rw-any]` | the D row keeps the identity; after a CL10 cleaner of `a.f[*]` the rows are `a.*(markT)/∅ → ret.*(markT)/{f}` D and the residual `a.*(markT)/∅ → ret.f.[rw-any](markT)` D | CHANGED (`mustRec_iff_ro`, `call_ro`; `kill_not_ro`, `sub_read_not_wo`) |

#### Spec §4.1 INV-M, the call row (round 34 form)

| CA1, CA4, CA14 (restricted), CA18, K6, K10, K13 | a moved callee leaf on a STAR or moved caller fact (CA18: the FLOW `$` fact read as a STAR fact, LX) | yes, by induction over the call depth | INFERENCE |

#### Spec §4 "Other positions, FLOW demand entries", the below cell of the column `x.p.*/demandExcl` (round 34 form)

| run 2 only: `x.p.*/demandExcl`; later runs: none | none |

#### Spec §4.2, the row ES2E3 (round 34 form)

| ES2E3 | as ES2E1 | B: `r = m(a);`, `r.$(markT)` N (ES2a) | `ret.$(markT)` N | same | `r = o2` |

#### Spec §4.2, the row ES2E4 (round 34 form)

| ES2E4 | B: `ret.*(markT)/∅ → x.f.[ro-any](markT)` D (BR7 at `ret.g = t;`, then BR4' at `t = x.f;`) and its FLOW form | F: `r = m(a);`, `a.[any-taint](markT)/∅` N above `x.f` (ES2d) | the must start `x.f.[any-taint](markT)/∅` N | `x.f.$(markT)` N; the FLOW entry gives `x.f.$` N (ES1e) | `a.f = o2` → `r.g = o2` |

#### Spec §5.1 LX, the row LX6 (round 34 form)

| LX6 | `ret.f = c;` `// field limit 1` | `c.g.$(markT)/{h}` in the TAINT `$` start `x.$(markT)` | `ret.f.[wo-any](markT)` D, on `Root` | no re-key: `x.$(markT) → ret.f.[wo-any](markT)` D | CT6 |

#### Spec §5 blurb, the sentence on the premise side (round 34 form)

The premise side (`canStoreInitial`, `insideDemand`, the C5 cut) reads `forget`
of the entry.

#### Spec §5.1 blurb, the sentence on the cut (round 34 form)

A restricted run has no cut at this boundary: `boundedSummaryResult` passes
the facts as they are (`BlockRunState.kt:904-909`); the cuts are the CT rows (§1).

#### Spec §7.3, the row PD1 (round 34 form)

| PD1 | `DemandStore.Builder.add`: `seen.add(method to owned)`, `scopedRows.add(key to owned)` `DemandStore.kt:464` | two equal pairs after normalization, one key | one pair; pair kinds join | two F rows of `m`: `x.[any-taint]/{g} → ret.[ro-any]` D (DC4) and `x.[any-taint]/∅ → ret.[wo-any]` D (DC6) both give (`ret.[any]`, `x.[any]`): `ro ⊔ wo = rw` |

#### Spec §7.3, the row PD5 (round 34 form)

| PD5 | the C2 entry index `entries.add(demand.entry, demand.entry)` `DemandStore.kt:550` | many pairs, one entry pattern | CURRENT: no kind, C2 reads `forget` (§4). NEW: the index keeps `entryKind`, the join of the pair kinds, a payload outside the key; ES1, ES2 and ES3 read it (§4) | `ret.[ro-any]` and `ret.[wo-any]` of two pairs: one entry `ret.[any]` |

#### Spec §11.1, the difference table (round 34 form)

The checks give these differences (OPEN; the theorem states the computed value; §11.2 proposes a fix for each):

| # | Example | Spec | Model | Lean |
| --- | --- | --- | --- | --- |
| X1 | CA14 (§2.2, VERIFIED) | OLD `r.[any](markT)` D, NEW `ro`/`rw` | `r.[any-taint](markT)/∅` D (`/{g}` with `{g}`; run 1 `/∅`): `below` keeps the must tail at a STAR target and `normalize` keeps a concrete-mark must fact (LD1 is for `*` only); a must fact, no kind | `ca14` |
| X2 | `callKind` (§2.1, VERIFIED) | — | an `[ro-any]` caller fact through a STAR identity row gives `rw` (no `callKind` case); `ro` holds | `star_row_any_caller_rw` |
| X3 | §4 FLOW, above, `[any]` added fact, `x.p.$` column (CURRENT) | `x.p.$` | none: `emit :22` (EXACT entry, ANY added, mark `*`) precedes the position test | `flow_above_any` |
| X4 | §4 FLOW, below, STAR column, run 2 | `x.p.*/demandExcl` | `x.p.*/∅` (`normalizeDemandFieldExclusion`); TAINT keeps `demandExcl` | `flow_below_run2` |
| X5 | ES2E3 | `ret.$(markT)` N | also `ret.$` N (FLOW entry, ES1a) | `es2e3` |
| X6 | ES2E4, CURRENT | the TAINT must start | also the FLOW must start `x.f.[any-taint]/∅` N | `es2e4` |
| X7 | ES2E5, NEW | "CURRENT" | CURRENT without the FLOW form (NF1) | `es2e5` |
| X8 | NZE6c, NEW | "same" (none) | `z.*/∅` N (EA1) | `nze6c` |
| X9 | LX6 | `c.g.$(markT)/{h}` | does not occur: a concrete `$` fact has no exclusion (`normalize`) | `lx_cuts` |
| X10 | C5 exit-depth cut (`offerDataPair:277-291`) | not in §5, §5.1 | modeled with the CT kinds (`wo` at `*/∅`): a model choice, no spec rule | `c5_cut` |

#### Spec §11.2 Fix proposals for X1-X10 (round 34, whole section)

Blurb: one proposal per difference of §11.1. Each gives a full example (the code of the caller and the callee, the
facts, the rows, the pairs), the value that the spec gives now, the value of the engine (CURRENT; NEW as the Lean model
computes it), and the proposed value and text. X1 and X2 change the VERIFIED part (§2.1, §2.2) and wait for the user.
X3-X9 correct example cells to the computed value and change no rule. X10 names an engine step that §5.1 omits and
gives it the cut kinds of §1. Every proposal: PROPOSED.

##### X1 CA14: a TAINT must fact keeps its tail through a D row

The spec applies LD1 to a concrete-mark must caller fact at the D STAR row of a TAINT STAR start and gets `[any]` D
with a kind. The engine keeps the must tail and the exclusion in the D layer: LD1 is a FLOW rule.

```
// callee w(a), analyzed from the TAINT STAR start a.*(markT)/∅ D (DS1; the entry a.[rw-any](markT))
return a;                       // row  a.*(markT)/∅ → ret.*(markT)/∅ D
// caller k, forward restricted run
x = src();                      // x.[any-taint](markT)/∅ N
r = w(x);                       // engine: r.[any-taint](markT)/∅ D
```

Engine path: the caller tree has `anyTail = [any-taint]`; at a STAR target its `any` leaf goes to
`put(layer, [any-taint], marks, factExcl ∪ edgeExcl)` (`EdgeApplication.kt:155`), with `layer = factLayer or
edgeDemand` = D (`:136`); in run 1 the cover drops a nonempty exclusion (`:176`, DS4). Only a FLOW tree turns a must or
`$` leaf into `[any]` at a D edge (`:100`, `:109-110`). Reference: `below` keeps the must tail at a STAR target
(`Reference.kt:284`); `normalize` makes `[any]` of a mark-`*` fact only (`:376`).

| # | Caller fact | Callee row | Spec now: OLD; NEW | Engine (CURRENT); NEW model | Proposed: OLD; NEW |
| --- | --- | --- | --- | --- | --- |
| CA14 | `x.[any-taint](markT)/∅` N | `a.*(markT)/∅ → ret.*(markT)/∅` D | `r.[any](markT)` D (LD1); restricted `r.[ro-any]`, run 1 `r.[rw-any]` | `r.[any-taint](markT)/∅` D in every run; NEW the same | `r.[any-taint](markT)/∅` D; same: a must fact has no kind |
| CA14' | `x.[any-taint](markT)/{g}` N | as CA14 | `r.[any](markT)` D; `r.[rw-any]` | restricted `r.[any-taint](markT)/{g}` D; run 1 `r.[any-taint](markT)/∅` D (the cover) | as the engine; no kind |
| CA14b | `x.[ro-any](markT)` D at `a` (`x = p.f;` on the start `p.*(markT)/∅` D, TR3) | as CA14 | — | `r.[any](markT)` D; NEW model `r.[rw-any](markT)` (no `callKind` case: X2) | `r.[any](markT)` D; restricted `r.[ro-any](markT)` (`moveKind`, X2), run 1 `r.[rw-any](markT)` |
| CA14c | `x.[any-taint](markT)/∅` N | after `clean(a);` `// rule: RemoveAllMarks(arg(0).f[*])` in `w` (CL10): `a.*(markT)/∅ → ret.*(markT)/{f}` D and the residual `a.*(markT)/∅ → ret.f.[rw-any](markT)` D | (the Why column of CA14) | `r.[any-taint](markT)/{f}` D and `r.f.[any](markT)` D; NEW `r.f.[rw-any](markT)` | as the engine |

Execution of CA14: `x = o1`, every location of `o1` holds `markT` → `r = o1`: the must claim holds at `r`; the fact is
D, a may fact, and nothing is confirmed from it (K.2).

Proposed text:

* §2.2 blurb: "A must or `*`-mark `$` fact through a D edge becomes `[any]` D (LD1: …)" → "A FLOW (mark `*`) must or
  `$` fact through a D edge becomes `[any]` D (LD1: …). A TAINT must fact keeps its tail and its exclusion in D
  (`EdgeApplication.kt:155`; K.2: a TAINT `[any-taint]` D fact is a may fact), and gets no kind."
* §2.2 case table, the row "TAINT D row with a STAR target": "a must caller fact: a must D fact, no kind (CA14,
  CA14'); an `[any]` caller fact: `moveKind` (X2) in a restricted run, `rw` in run 1 (CA14b)".
* K.2, the MD table (where a TAINT `[any-taint]` D fact comes from) gets the row "MD8 | restricted F | `r = w(x);` |
  `x.[any-taint](markT)/∅` N; the callee row `a.*(markT)/∅ → ret.*(markT)/∅` D of a TAINT STAR start (DS8) |
  `r.[any-taint](markT)/∅` D | the D layer of the start (DS1), not a widening: the must claim holds, the fact stays a
  may fact | `EdgeApplication.kt:136`, `:155`".
* The rows CA14, CA14', CA14b, CA14c replace CA14. The `ro` that U-K11 and INV-M (§4.1; the table of moved leaves,
  "CA14 (restricted)") cite comes from CA14b.

Lean: `ca14` (CA14, CA14'). R0: the CURRENT shape, no new fact.

##### X2 `callKind`: an `[any]` caller fact through a STAR-target row (`moveKind`)

§2.1 defines `callKind` for a row with an `[any]` target. An `[any]` caller fact also gives an `[any]` result through a
row with a STAR target (`src.*/E → dst.*/E'`, a move of the premise object): `below` at the premise path (W6,
`Reference.kt:283`) and at a field below it (`:280`; an excluded field gives none, `:277`), `above` above it
(`:308-309`). No case covers it, so the result is `rw`. The row claims identity on `Inst(E ∪ E')`, so the kind of the
caller fact carries over where no excluded field cuts the region: the call form of TR6 and TR6' (`move_keeps`).

```
moveKind(callerFact, row) :=      -- row src.*/E → dst.*/E' that keeps its identity claim (K.2: N, or a TAINT D row
                                  -- in a restricted run); rowExcl := E ∪ E' (the edge exclusion, summaryEdge);
                                  -- the result is dst·rest.[any] D
  k    a.[k-any] at src·rest below src, first(rest) ∉ rowExcl (else no result)                 (move_keeps)
  k    a.[k-any] at src, rowExcl = ∅                                  (start_identity; ro: call_ro, cover_may; wo: call_wo)
  ro   a.[ro-any] above src, rowExcl = ∅                                                       (cover_may, call_ro)
  ro   a.*/callerExcl N above src, first(src − a) ∉ callerExcl, rowExcl = ∅; SAVED_OPPOSITE only (cover_above, call_ro)
  rw   otherwise: a run-1 D STAR row (no identity claim, K.2); rowExcl ≠ ∅ at or above src (a written field of dst
       holds another value: kill_not_ro; a source that reached an excluded field reaches nothing:
       cut_star_exclusion_not_wo); a wo caller fact above src (a part of a wo value: sub_read_not_wo)
callKind(callerFact, row) := moveKind(callerFact, row) for a row with a STAR target; the cases of §2.1 otherwise
```

Examples, `y = w(x);` (F and B; `w(a)`, result `ret`); the caller fact comes from the start `p.*/∅` N unless stated:

| # | Callee `w` | Row | Caller fact | After: CURRENT | Spec now | Proposed | Why | Lean |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| MV1 | `return a;` | `a.*/∅ → ret.*/∅` N | `x.[ro-any]` D at `a` (`x = p.f;`, TR1) | `y.[any]` D | `y.[rw-any]` | `y.[ro-any]` | `y·q` is `x·q`, which comes from `p.f·q` | `star_row_any_caller_rw` (now); `start_identity`, `call_ro`, `cover_may` |
| MV2 | `return a;` | as MV1 | `x.[wo-any]` D at `a` | `y.[any]` D | `y.[rw-any]` | `y.[wo-any]` | every location that reached `x` reaches `y` | `start_identity`, `call_wo` |
| MV3 | `return a;` | as MV1 | `x.f.[ro-any]` D below `a` | `y.f.[any]` D | `y.f.[rw-any]` | `y.f.[ro-any]` | the region `y.f` is the region `x.f` | `move_keeps` |
| MV4 | `ret = new O(); ret.h = a; return ret;` | `a.*/∅ → ret.h.*/∅` N | `x.[ro-any]` D at `a` | `y.h.[any]` D | `y.h.[rw-any]` | `y.h.[ro-any]` | the object `x` moves below `h` | `start_identity`, `call_ro` |
| MV5 | `a.g = c; return a;` | `a.*/∅ → ret.*/{g}` N | `x.[ro-any]` D or `x.[wo-any]` D at `a` | `y.[any]` D | `y.[rw-any]` | `y.[rw-any]` | `y.g` holds `c` (not `ro`); what reached `x.g` reaches nothing (not `wo`) | `kill_not_ro`, `cut_star_exclusion_not_wo` |
| MV6 | as MV5 | as MV5 | `x.g.[ro-any]` D below `a` | none: `g` is excluded (`Reference.kt:277`) | none | none | — | CURRENT |
| MV7 | `return a.f;`, from the start `a.f.*/∅` (the entry `a.f.[any]`) | `a.f.*/∅ → ret.*/∅` N | `x.[ro-any]` D above `a.f`; `x.[wo-any]` D | `y.[any]` D | `y.[rw-any]` | `y.[ro-any]`; `y.[rw-any]` | `y` is the part `x.f` of `x`: `ro` stays, `wo` does not | `cover_may`, `call_ro`; `sub_read_not_wo` |
| MV8 | CA14b: `return a;` from the TAINT start `a.*(markT)/∅` D | `a.*(markT)/∅ → ret.*(markT)/∅` D | `x.[ro-any](markT)` D at `a` | `y.[any](markT)` D | `y.[rw-any](markT)` | restricted `y.[ro-any](markT)`; run 1 `y.[rw-any](markT)` | a TAINT D STAR row keeps its identity in a restricted run, not in run 1 (K.2) | as MV1 |
| MV9 | `return a.f;`: its B record `ret.*/∅ → a.f.*/∅` N, read in F through the reversed leaf (`SAVED_OPPOSITE`, `satisfies` `Reference.kt:189-191`; `revEdge`) | `a.f.*/∅ → ret.*/∅` N | `x.*/∅` N above `a.f` (`x = p;`) | `y.[any]` D (`above`: a STAR fact loses its correlation, `:308-309`) | `y.[rw-any]` | `y.[ro-any]` | `y·q` is `x.f·q`, which is `p.f·q` (the identity `x.*/∅`) | `cover_above`, `call_ro`; occurrence not traced |

Readers: the new `ro` results reach the key rule (§2.3) and, as pair kinds, ES1 and ES2 (§4); the new `wo` results
reach ES3. R0 holds: one result per application, the CURRENT shape. INV-M (§4.1) gets the row "MV1-MV8: a move of a
moved leaf (`move_keeps`); MV9: a part of an identity (`read_star_moved`)".

Proposed text: §2.1 gets the `moveKind` block after the `callKind` block and the rows MV1-MV9; the §2.2 case table
cites it (X1).

##### X3 §4, a FLOW `$` entry and an `[any]` added fact above it: none

The table "Other positions, FLOW demand entries" gives `x.p.$` in the column `x.p.$` for an `[any]` or `[any-taint]`
added fact above the entry. `emit` returns none for every `[any]` added fact at a FLOW `$` entry, before it looks at
the position (`RestrictedInitialPolicy.kt:22`, "Only a concrete MAY witness can supply a provisional exact data
point"). C2K and the matrix at equal paths already say so (`none (:22)`). Besides, a FLOW `$` entry does not occur in a
run: `DemandStore.add` rejects it (`DemandStore.kt:453-455`, "A typed abstract demand entry has ANY or STAR tail"), and
`validateIncoming` checks it at every run start (`:101-105`, `:112-115`). The two FLOW `$` columns are values of `emit`,
not run states.

```
emit(entry = x.f.$ (mark *), added = x.[rw-any] D)       = none      -- :22
emit(entry = x.f.$ (mark *), added = x.[any-taint]/{g} N) = x.f.$ N   -- :53-54, :60; f ∉ {g}
emit(entry = x.f.*/∅,        added = x.[rw-any] D)       = x.f.$ N   -- :60; a STAR entry: :22 does not apply
```

| Added fact at `x` | Spec now (CURRENT, NEW) | Engine (CURRENT); NEW | Proposed cell |
| --- | --- | --- | --- |
| `x.[rw-any]` D (every kind) | `x.f.$` | none; NEW none | none (`:22`) |
| `x.[any-taint]/{g}` N (`f ∉ {g}`) | `x.f.$` | `x.f.$` N; NEW the same | `x.f.$` |

Proposed text: the cell "`x.p.$`" of the column `x.p.$`, row "above: …, tail `[any]` or `[any-taint]`" → "`[any]`:
none (`:22`); `[any-taint]/excl`: `x.p.$`"; under both FLOW tables: "A FLOW `$` entry does not occur in a run
(`DemandStore.kt:453-455`, `validateIncoming` `:101-105`); its columns give the value of `emit`." Lean:
`flow_above_any`, `flow_above_must`.

##### X4 §4, a FLOW STAR entry and an added fact below it in run 2: `x.p.*/∅`

The table "Other positions, FLOW demand entries" gives the run-2 start `x.p.*/demandExcl` for an added fact below a
FLOW STAR entry. `emit` first drops the exclusion of a FLOW STAR entry (`normalizeDemandFieldExclusion`,
`RestrictedInitialPolicy.kt:17`) and then gives `result(p, STAR, d.exclusion)` with `d.exclusion = ∅` (`:43`). The
position test reads the normalized entry too, so an added fact through an excluded first field also gets the start. In a
run the stored entry has `∅` anyway (`DemandStore.add` `:443`). A TAINT STAR entry keeps its exclusion (the
normalization is for mark `*` only).

```
// callee m(x), run 2; FLOW pair entry x.f.*/{h} as produced (stored as x.f.*/∅, DemandStore.kt:443)
// caller k: r = m(a); added fact a.f.g.*/∅ N, or a.f.h.*/∅ N
emit(x.f.*/{h}, x.f.g.*/∅)               = x.f.*/∅ N      -- spec now: x.f.*/{h}
emit(x.f.*/{h}, x.f.h.*/∅)               = x.f.*/∅ N      -- h is admitted after the normalization
emit(x.f.*(markT)/{h}, x.f.g.*(markT)/∅) = x.f.*(markT)/{h} D, and CURRENT its FLOW form x.f.*/{h} N
emit(x.f.*(markT)/{h}, x.f.h.*(markT)/∅) = none           -- h excluded
```

Proposed text: the FLOW cell → "run 2 only: `x.p.*/∅` (`:17` drops the entry exclusion; the stored entry has `∅`,
`DemandStore.kt:443`); later runs: none"; the FLOW column header `x.p.*/demandExcl` → `x.p.*/∅`, and in the matrix at
equal paths `x.*/demandExcl` → `x.*/∅`. Lean: `flow_below_run2`, `taint_below_run2`.

##### X5 ES2E3: the FLOW entry gives `ret.$` N too

```
// producer m(x), F: ret = x.f; on the starts x.*(markT)/∅ D and x.*/∅ N
//   rows x.*(markT)/∅ → ret.[ro-any](markT) D (TR3), x.*/∅ → ret.[ro-any] D (TR1)
//   B pairs of the consumer: TAINT entry ret.[ro-any](markT), FLOW entry ret.[ro-any]
// consumer k, B: r = m(a); added fact r.$(markT) N (at ret)
```

| Entry | Spec now: CURRENT; ES2 | Engine (CURRENT); NEW | Proposed |
| --- | --- | --- | --- |
| TAINT `ret.[ro-any](markT)` | `ret.$(markT)` N; same | `ret.$(markT)` N; same (ES2a) | as now |
| FLOW `ret.[ro-any]` (`markSub(*, markT)`; the start binds `*`) | not listed | `ret.$` N; same (ES1a) | `ret.$` N; same |

Proposed text: ES2E3 CURRENT starts "`ret.$(markT)` N" → "`ret.$(markT)` N, and `ret.$` N from the FLOW entry"; the ES2
column "same" stays. Values: `r = o2`. Lean: `es2e3`.

##### X6 ES2E4: CURRENT has the FLOW must start too

```
// producer m(x), B: t = x.f; ret.g = t; read backward from the start ret.*(markT)/∅ D:
//   rows ret.*(markT)/∅ → x.f.[ro-any](markT) D (BR7, BR4') and its FLOW form ret.*/∅ → x.f.[ro-any] D
//   F pairs of the consumer: TAINT entry x.f.[ro-any](markT), FLOW entry x.f.[ro-any]
// consumer k, F: r = m(a); added fact a.[any-taint](markT)/∅ N (above x.f)
```

| Entry | Spec now: CURRENT; ES2 | Engine (CURRENT); NEW | Proposed |
| --- | --- | --- | --- |
| TAINT `x.f.[ro-any](markT)` | must start `x.f.[any-taint](markT)/∅` N; `x.f.$(markT)` N (ES2d) | the same | as now |
| FLOW `x.f.[ro-any]` | not listed in CURRENT; `x.f.$` N (ES1e) | must start `x.f.[any-taint]/∅` N; `x.f.$` N | CURRENT: must start `x.f.[any-taint]/∅` N; NEW: `x.f.$` N |

Proposed text: ES2E4 CURRENT starts → "the must starts `x.f.[any-taint](markT)/∅` N and `x.f.[any-taint]/∅` N (the
FLOW entry)". Values: `a.f = o2` → `r.g = o2`. Lean: `es2e4`.

##### X7 ES2E5: NEW is CURRENT without the FLOW form

```
// producer m(x) with two pairs of one TAINT entry pattern ret.[any](markT) (B consumer):
//   (ret.[ro-any](markT), x.*(markT)/∅) ro and (ret.[rw-any](markT), x.g.*(markT)/∅) rw: entryKind = ro ⊔ rw = rw
// consumer k, B: r = m(a); added fact r.g.*(markT)/∅ D (below ret)
```

| Spec now: CURRENT; NEW | Engine (CURRENT) | NEW (NF1: `entryKind = rw`, so no ES2) | Proposed |
| --- | --- | --- | --- |
| "CURRENT"; "CURRENT: `entryKind = rw`" | `ret.g.*(markT)/∅` D at the first field end, its FLOW form `ret.g.*/∅` N, the companion `ret.$` N | `ret.g.*(markT)/∅` D and the companion `ret.$` N | CURRENT: the three starts; NEW: `ret.g.*(markT)/∅` D, `ret.$` N (NF1) |

Proposed text: the ES2E5 cells as in the last column; the ES2 column → "NF1, not ES2: `entryKind = rw`". Lean: `es2e5`.

##### X8 NZE6c: EA1 gives the start

```
// callee n(z): an F pair with the entry z.g.[rw-any] (a hand-off, §7)
// caller k: r = m(p); gives r.*/∅ D (CURRENT: the NZ4 row of NZE6); then
n(r);                                   // added fact r.*/∅ D, strictly above the entry z.g
```

| Added fact | Spec now: CURRENT; NEW | Engine (CURRENT); NEW | Proposed: CURRENT; NEW |
| --- | --- | --- | --- |
| `r.*/∅` D | none; "same" | none (`RestrictedInitialPolicy.kt:53-61`); EA1: `z.*/∅` N (§4.4) | none; EA1 `z.*/∅` N, which covers `z.g`; NEW has no such input (NZ-R1) |
| `r.[rw-any]` D (the `$` D edge with LD1) | `z.g.*/∅` | `z.g.*/∅` N; the same | as now |

Proposed text: the NZE6c NEW cell "same" → "EA1: `z.*/∅` N (§4.4); NEW has no NZ4 input (NZ-R1)"; the class cell:
append "EA1 serves the flow of `r.g` into `n` for a STAR added fact". Lean: `nze6c`.

##### X9 LX6: a TAINT `$` fact has no exclusion

LX6 has the fact `c.g.$(markT)/{h}`. A TAINT `$` fact never has an exclusion: a write below it keeps `$/∅` (`below`
`Reference.kt:281-282`), `normalize` drops it (`:382`), and a TAINT trie node holds `$` marks without an exclusion
(`TaintLeaves.exact`, `leafViews`). The TAINT `$` start claims its root only (`Root`), so a write below does not touch
the claim.

```
// callee m(x), forward restricted run, the TAINT $ start x.$(markT) (ES2 at an ro entry); field limit 1
x.h = w;                        // x.$(markT): the concrete $ fact keeps no exclusion
c.g = x;                        // c.g.$(markT)
ret.f = c;                      // ret.f.g.$(markT) cut to ret.f.[wo-any](markT) D, on Root (CT6, exact_start_wo)
```

| # | Fact before | Spec now | Engine (CURRENT); NEW | Proposed |
| --- | --- | --- | --- | --- |
| LX6 | `c.g.$(markT)` in the TAINT `$` start `x.$(markT)`, after `x.h = w;` | `c.g.$(markT)/{h}` → `ret.f.[wo-any](markT)` D | `ret.f.[any](markT)` D; NEW `ret.f.[wo-any](markT)`; stored row `x.$(markT) → ret.f.[wo-any](markT)` D (no re-key) | the fact `c.g.$(markT)`; the rest as now |

Proposed text: LX6 "`c.g.$(markT)/{h}`" → "`c.g.$(markT)` (`x.h = w;` before it: a TAINT `$` fact has no exclusion,
`Reference.kt:281-282`, `:382`; the claim is the root)". Lean: `lx_cuts`.

##### X10 §5.1: the exit-depth cut of C5 (NZ5c)

C5 cuts each restricted tree at the counted depth of the pair exit plus one, at most the field limit
(`DemandStore.offerDataPair` `:277-291`: `budget = depth + 1`, or `fieldLimit` when `depth ≥ fieldLimit`;
`ops.limit` → `limitFacts`). A leaf deeper than the budget becomes `[any]` D at the budget. §5 and §5.1 do not name
this step; the §5.1 blurb says "A restricted run has no cut at this boundary", which holds for the block boundary
(`boundedSummaryResult`) and not for the intersection. The step changes the shape (CURRENT) and needs a kind (NEW).
The proposal: the cut kinds of §1 (CT1-CT7), with the row premise as the start.

```
cutC5(premise → leaf, exit) := limit(leaf, budget)       -- budget = counted(exit) + 1, at most fieldLimit
  kind of a cut leaf (the CT rows, the row premise as the start):
    [k-any]                    wo → wo (CT4); ro, rw → rw (CT3, CT5)
    */E, an identity leaf      E ⊆ premiseExcl → wo (CT1); else rw (CT2)
    $ of a TAINT $ premise     wo on Root (CT6); a $ leaf of a STAR premise → rw (CT6')
    [any-taint]/E              rw (CT7)
-- a FLOW $ premise is */∅ here (NZ1 runs first), so a FLOW $/E leaf is the */E case (LX: CT6, CT6x)
-- leaves that the cut moves to one path become one leaf, and their kinds join (K.4)
```

Order: NZ1 → the restriction (NZ2, NZ3, NZ4, NZ5 in `packRestrictedSelections`) → NZ5c → NZ6.

```
// callee m(x), forward restricted run (field limit 5), the start x.*/∅ N
P p = new P(); p.g = x;
O ret = new O(); ret.f = p;
return ret;                     // raw row x.*/∅ → ret.f.g.*/∅ N
// the pair (x.[rw-any], ret.*/∅): the exit ret.*/∅ has 0 counted fields, so the budget is 1
```

| # | Raw row | Exit (budget) | Published: CURRENT | Published: NEW | Rule |
| --- | --- | --- | --- | --- | --- |
| C5C1 | `x.*/∅ → ret.f.g.*/∅` N | `ret.*/∅` (1) | `x.*/∅ → ret.f.[any]` D | `x.*/∅ → ret.f.[wo-any]` D | CT1: every `x·q` is at `ret.f.g·q` (`cut_star_wo`); `ret.f.h` has no source (`cut_not_ro`) |
| C5C2 | `x.*/∅ → ret.f.g.*/{h}` N (`p.g.h = w;` after `p.g = x;`) | `ret.*/∅` (1) | `x.*/∅ → ret.f.[any]` D | `x.*/∅ → ret.f.[rw-any]` D | CT2 (`cut_star_exclusion_not_wo`) |
| C5C3 | `x.*/∅ → ret.f.g.[ro-any]` D (`p.g = x.k;`, TR1) | `ret.*/∅` (1) | `x.*/∅ → ret.f.[any]` D | `x.*/∅ → ret.f.[rw-any]` D | CT3 (`cut_not_ro`, `sub_read_not_wo`) |
| C5C4 | `x.[any-taint]/∅ → ret.f.g.[any-taint]/∅` N (the must start) | `ret.*/∅` (1) | `x.[any-taint]/∅ → ret.f.[any]` D | `x.[any-taint]/∅ → ret.f.[rw-any]` D | CT7 |
| C5C5 | `x.$(markT) → ret.f.g.$(markT)` N (a TAINT `$` start) | `ret.*(markT)/∅` (1) | `x.$(markT) → ret.f.[any](markT)` D | `x.$(markT) → ret.f.[wo-any](markT)` D | CT6 (`exact_start_wo`) |
| C5C6 | `x.*/∅ → ret.f.g.h.*/∅` N | `ret.f.*/∅` (2) | `x.*/∅ → ret.f.g.[any]` D | `x.*/∅ → ret.f.g.[wo-any]` D | CT1 |
| C5C7 | `x.*/∅ → ret.f.*/∅` N | `ret.*/∅` (1) | kept | kept | no cut |

Execution of C5C1: `x = o1` → `ret = o3`, `o3.f = o2`, `o2.g = o1`: every location of `o1` lands in the region of
`ret.f` (`wo`); `ret.f.h` holds no value of `o1` (not `ro`).

Proposed text: §5.1 gets the step row NZ5c ("the exit-depth cut | `offerDataPair` `DemandStore.kt:277-291` | C5C1 |
`x.*/∅ → ret.f.[any]` D | `x.*/∅ → ret.f.[wo-any]` D | CHANGED: the CT kind") and the `cutC5` block; the §5.1 blurb
sentence → "The block boundary has no cut (`boundedSummaryResult` passes the facts, `BlockRunState.kt:904-909`); the
intersection cuts each restricted tree at the exit depth plus one (NZ5c)"; the §5 blurb "(`canStoreInitial`,
`insideDemand`, the C5 cut) reads `forget` of the entry" → "(`canStoreInitial`, `insideDemand`) reads `forget` of the
entry; NZ5c reads the depth of the exit". Lean: `c5_cut` (`cutKind`, `limitNew`, `Policy.c5Budget`).

### 10.14 Text moved out of the spec (round 36, 6 Dec 2026)

Blurb: round 36 answered X3 again, added the examples of X3, X7 and X8, and corrected CP-S2 and IM1 (§3). The blocks
below are the spec text before round 36, word for word.

#### Spec §11.2 blurb, last sentence (round 35 form)

revised proposal, with the code and the facts. Each: PROPOSED.

#### Spec X3 heading (round 35 form)

#### X3 A FLOW `$` entry and an `[any]` added fact: none breaks C2K, and the entry does not occur in a run

#### Spec X3 paragraph, last sentence (round 35 form)

added fact". It does no harm only because no run offers a FLOW `$` entry to `emit` (VERIFIED, code read, round 35):

#### Spec X3 table, static carry row (round 35 form)

| the run-2 static carry | a FLOW `$` static actual gives a FLOW `$` entry, offered only against its own leaf; an `[any]` actual gives an `[any]` entry | `staticCarry` `DemandStore.kt:403-408`, `:177` |

#### Spec X3 proposal, INV-F$ and C2K bullets (round 35 form)

* INV-F$, a new invariant (VERIFIED in code; for the static completion by the run-1 shapes only): no FLOW `$` demand
  entry reaches C2 in a run. Under both FLOW tables of §4: "A FLOW `$` entry does not occur in a run (INV-F$); its
  columns give the value of `emit`."
* C2K: the exception "a FLOW `$` entry takes no `[any]` added fact (`:22`)" → "a FLOW `$` entry does not occur in a run
  (INV-F$)". C2K then holds on every entry of a run, with no exception for `:22`.

#### Spec X3 Lean line (round 35 form)

Lean: `flow_above_any` (the `emit` value), `flow_above_must`.

#### Spec X7 table lead-in (round 35 form)

What the companion of a TAINT entry does (round 35):

#### Spec X7 CP-S2 row (round 35 form)

| CP-S2 | no TAINT pair stores its rows | the C5 image of a pair with the entry mark `markT` holds no start with the mark `*` (`renderedMark` `RestrictedInitialPolicy.kt:133-135`; IM1). A row that C5 drops is not stored: only the admitted pieces reach `addAdmittedAll` (`retainSummary` `BlockRunState.kt:947-969`), and records persist from the stored summaries (`RecordStore.persist`), so no record either | VERIFIED (code read); `companion_taint_not_in_image` |

#### Spec X7 sentence before ES2E5 (round 35 form)

So at a TAINT-only entry the companion is work whose rows reach no store. ES2E5:

#### Spec X7 Lean line (round 35 form)

Lean: `es2e5`, `companion_taint_not_in_image`.

#### Spec §4 law table, IM1 row (round 35 form)

| IM1 | C5 admits its starts | every NEW start with the entry mark is in the NEW C5 image (§5.2); the mark-`*` companion of a TAINT entry binds only to a FLOW pair (`renderedMark`, CURRENT) | `emit_in_image_new`, `companion_taint_not_in_image` |

#### Spec header, In short, last sentence (round 35 form)

(EE1, §4.5); the C5 exit-depth cut gives the CT kinds (NZ5c, §5.1). Open: the engine issue G1 (§10); X3, X7, X8
(§11.2).

#### Spec §11.1 checked list (round 35 form)

RV1-RV2, the §5 cells, RF1-RF2, NZ1-NZ6, NZ5c (C5C1-C5C7), LX, NZE, IAE1-IAE3, LF, ST1-ST11, SB3, DV-N2, XR1/HN, the §9 rows, and the
tree form (`trees_*`).

#### Spec, a line citing `DemandStore.kt:453-455` (round 35 form; the check is at `:454-456`)

| local, scoped and control demand rows | no: `Builder.add` rejects it ("A typed abstract demand entry has ANY or STAR tail"); `validateIncoming` checks every row at the run start | `DemandStore.kt:453-455`, `:489`, `:96-116`; the entry trie holds only these entries (`index` `:543-558`) |

### 10.15 Text moved out of the spec (round 37, 6 Dec 2026)

Blurb: round 37 applied X3 (INV-F$, §4.6), X7 (CP1, §4.3.1) and X8 (NZE6c, EAC1-EAC10) and removed §11.2 (§3). The
blocks below are the spec text before round 37, word for word; in §11.2 the headings are one level down.

#### Spec §11.2 (whole section; round 36 form)

#### 11.2 Open fixes: X3, X7, X8

Blurb: round 34 proposed one fix per difference of §11.1 (the text: history §10.13). Round 35 applied X1, X2, X4 (as
EE1, §4.5), X5, X6, X9 and X10. The user asked about X3, X7 and X8; each part below answers the question and gives the
revised proposal, with the code and the facts. Round 36 added the examples the user asked for: X3 where a FLOW `$`
fact meets C2 (XF1-XF7), X7 the demand, the added fact and the starts of each case (CP-E1-CP-E7), X8 the same for the
added facts above an entry (EX8-1-EX8-10). Each: PROPOSED.

##### X3 A FLOW `$` entry and an `[any]` added fact: none breaks C2K, and the pair does not occur in a run

The user: "X3 -- looks unsound, please verify the proposal". Verified: the round-34 cell "none (`:22`)" is the value
of `emit`, and as a C2 rule it is unsound. The region of the entry `x.p.$` is the location `x.p`. An `[any]` added fact
at or above `x.p` may hold it, so the two share `x.p`, and `:22` gives no start that holds it (C2K). The same is true
of the cell "none (`:22`)" of the matrix at equal paths and of the C2K exception "a FLOW `$` entry takes no `[any]`
added fact". It does no harm only because no run offers `emit` a FLOW `$` entry together with an `[any]` added fact
(VERIFIED, code read, rounds 35-36; the steps XF1-XF7 below):

| Entry source of C2 | A FLOW `$` entry? | Code |
| --- | --- | --- |
| local, scoped and control demand rows | no: `Builder.add` rejects it ("A typed abstract demand entry has ANY or STAR tail"); `validateIncoming` checks every row at the run start | `DemandStore.kt:454-456`, `:489`, `:96-116`; the entry trie holds only these entries (`index` `:543-558`) |
| the local scan of run 3 onward | no: the same trie | `scanLocalInitials` `DemandStore.kt:139-155` |
| the run-2 static carry | yes, with its own leaf only: a FLOW `$` static actual gives the entry `guidancePattern(actual)`, the same `$` pattern, offered against that leaf and no other (XF6); an `[any]` actual gives an `[any]` entry. So never a FLOW `$` entry with an `[any]` added fact | `staticCarry` `DemandStore.kt:403-408`, `:177` |
| the run-2 static completion (writer, reader, bridge entries) | not made, by the shape of run 1, not by a check. An entry is the `to` endpoint of a run-1 guidance edge (`StaticGuidance.kt:793`, `PackedGuidanceCatalog.kt:114`). Normalized seeds pass `normalizeFlowSummary` (EXACT → STAR). Raw seeds (lost static-write rows `JoinedStaticGuidance.kt:100`, writer-binding outputs `OwnedJoinedStaticWriterBinding.kt:110`) have no tail check, but run 1 makes no FLOW `$` leaf: FLOW initials are STAR (`Run1RequestMatching.kt:95`), JVM FLOW edges have STAR or `[any]` targets (`JIRRuleForms.kt:110`, `:566`), an edge with a concrete premise drops a FLOW fact (`MarkGate.kt:20`), a D EXACT result becomes `[any]` (`EdgeApplication.kt:101`, `:110`, `:118`) | `StaticEntryLookup.kt`, `StaticGuidance.kt:501-522` |
| other callers of `emitAdmissions` | none in production: `InitialEmissionResults.offer`, `InitialDemandResults.has` and `requireFamily` (`DemandResultCoverage.kt:181`, `:208`, `:212`) serve the sources above; `emitInitials` (`Demand.kt:45`) and `Reference.kt:155` have no main caller | — |

The user (round 36): "X3 -- how is it possible that $ Flow never reaches the C2? We emit $ flow, we propagate $, so it can
reach the C2".

Answer: C2 has two inputs, the added fact (the caller fact at the call) and the demand entry (the pair of the callee
from the hand-off, or a static entry of run 2). A propagated FLOW `$` fact reaches C2 as the added fact at every call it
meets (XF2). On a static field it also reaches C2 as an entry, through the run-2 static carry (XF6). The X3 cell needs a
FLOW `$` entry and an `[any]` added fact at once. The hand-off never makes a FLOW `$` entry (XF3-XF5), and the static
carry pairs its `$` entry only with the same `$` fact (XF6). So the cell does not occur. Round 35 said "no FLOW `$` entry
reaches C2"; XF6 shows that this was too strong, and INV-F$ below is stated for the pair.

Program (F, run 2; `$` is the EXACT tail, the mark `*`):

```
m(x) {            // a call of m gave the FLOW $ start x.$ N (the companion below an [rw-any] entry, or ES1)
  y = id(x);      // id(a): the pair (a.[rw-any], ret.*/∅) rw and the D row a.*/∅ → ret.*/∅ D
  S.f = x;        // a static field: the caller fact S.f.$ N
  g();            // g reads S.f
  return y;
}
n(x) { return x; }   // with the start x.$ N: the row x.$ → ret.$ N
```

| # | Step | The facts | Code |
| --- | --- | --- | --- |
| XF1 | the start | `x.$` N at the entry of `m` | `emitAdmissions` `RestrictedInitialPolicy.kt:80-84` (the companion); ES1 (§4.1) |
| XF2 | C2 at `y = id(x)` | the ADDED fact `a.$` N (`x.$` N bound to `a`) against the entry `a.[rw-any]`: the start `a.$` N (CURRENT and NEW) | `emit` `:29-37` |
| XF3 | the summary application at `y = id(x)` | `x.$` N through the D row `a.*/∅ → ret.*/∅` D: `y.[any]` D (CURRENT), `y.[rw-any]` D (NEW, LD1). Through an N row `a.*/∅ → ret.*/∅` N it stays `y.$` N | the result layer is the caller layer or the row layer (`EdgeApplication.kt:81`); a D result of an EXACT or must caller fact has the tail ANY (`:101`, `:109`, `:117`) |
| XF4 | the exit rows of `m` and `n` | `x.$ → ret.[any]` D (`m` returns `y`) becomes `x.*/∅ → ret.[any]` D; `x.$ → ret.$` N (`n`) becomes `x.*/∅ → ret.*/∅` N (NZ1) | `normalizeFlowSummary` before C5 and the store (`BlockRunState.kt:921`); the stores reject a FLOW EXACT summary (`assertCanonicalFlowSummary`: `RunSummaries.kt:71`, `RecordStore.kt:265`, `PublicationIndex.kt:25`) |
| XF5 | the hand-off to run 3 | the D row of `m` gives the pair (`ret.[any]`, `x.*/∅`): the ENTRY of run 3 is `ret.[any]`, not `ret.$`. The N row of `n` is not handed off (HS1) | `selectedForHandoff` `Demand.kt:136-140` (N rows only for a multi-premise premise and a backward ZERO premise); `projectSummaryGuidance` `HandoffCompactor.kt:111-125`; `guidancePattern` keeps the tail (`StaticGuidance.kt:50-57`); a FLOW `$` entry would stop the run at the check `DemandStore.kt:454-456` |
| XF6 | C2 at `g()` | the leaf `S.f.$` N is the added fact; the static carry offers the ENTRY `S.f.$` against this leaf only: the start `S.f.$` N (the `$`-at-`$` cell) | `staticCarry` `DemandStore.kt:403-408`, offered at `:177`; `emit` `:29-37` |
| XF7 | the X3 cell | a FLOW `$` entry with an `[any]` added fact: none (`:22`). No step above makes this pair | `emit :22` |

Not traced end to end: the run-2 static completion (the table above: absent by the run-1 shapes), and the N rows of a
backward ZERO premise and of a multi-premise premise. `normalizeFlowSummary` does not re-key them (the ZERO premise has
the concrete mark ZERO, `ApManager.kt:144`; a premise set is not FLOW, `Premise.kt:19`); a FLOW `$` leaf there would
stop the run at `DemandStore.kt:454-456` (INFERENCE: no run stops there).

```
// the cells are values of emit, not run states
emit(entry = x.f.$ (mark *), added = x.[rw-any] D)        = none      -- :22; the location x.f lies in no start
emit(entry = x.f.$ (mark *), added = x.[any-taint]/{g} N) = x.f.$ N   -- :53-54, :60; f ∉ {g}
emit(entry = x.f.*/∅,        added = x.[rw-any] D)        = x.f.$ N   -- :60; a STAR entry: :22 does not apply
```

Proposal (revised):

* INV-F$, a new invariant (VERIFIED in code; for the static completion by the run-1 shapes only): in a run C2 never
  gets a FLOW `$` entry together with an `[any]` added fact. A FLOW `$` entry comes only from the run-2 static carry,
  with its own `$` leaf as the added fact (XF6). Under both FLOW tables of §4: "A FLOW `$` entry meets no `[any]` added
  fact in a run (INV-F$); these cells give the value of `emit`."
* C2K: the exception "a FLOW `$` entry takes no `[any]` added fact (`:22`)" → "a FLOW `$` entry meets no `[any]` added
  fact in a run (INV-F$)". C2K then holds on every pair of entry and added fact of a run, with no exception for `:22`.
* The cells: the FLOW "above" row, column `x.p.$`: "`[any]`: none (`:22`, INV-F$); `[any-taint]/excl`: `x.p.$`"; the
  matrix at equal paths keeps "none (`:22`)" and adds "INV-F$".
* For the implementation (optional; no flag in either form): a check at the raw static seeds that a FLOW endpoint has
  no EXACT tail, so that INV-F$ holds by a check and not only by the run-1 shapes; or drop `:22`, so that `emit` meets
  C2K for a FLOW `$` entry too (`x.p.$` N; no change in a run).

Lean: `flow_above_any` (the `emit` value), `flow_above_must`, `x3_flow_dollar_life` (XF2-XF7).

##### X7 The companion `x.p.$` N at a TAINT entry: no rule needs it

The user: "X7 -- didn't get why we have ret.$ fact. We have not Flow demand. So, which rule forces us to emit Flow
companion?"

Answer: no rule of this spec needs it. CURRENT `emitAdmissions` (`RestrictedInitialPolicy.kt:80-84`) adds the companion
`x.p.$` with the mark `*`, N, at every `[any]` entry, TAINT too, when the added fact is strictly below the entry: the
test reads the entry tail and the paths, not the entry mark. It is the "conditional EXACT/FLOW prefix probe" of
`spec/non-empty-may.md` §3.3 ("an explicit structural exception, selected by the user"), written for MAY demand of
every mark. NF1 (§4) copied it (`emitAdmissionsNEW := {primary} ∪ {x.p.$ N if demand = x.p.[any] …}`), and the §4 TAINT
tables list it.

The user (round 36): "X7 -- add a concrete examples: demand, added fact, emission". The examples are CP-E1-CP-E7
below.

What the companion of a TAINT entry does (rounds 35-36):

| # | Step | Content | Label |
| --- | --- | --- | --- |
| CP-S1 | C2K holds without it | the primary at the first field end covers the added fact (E3-S1) | VERIFIED (code read); `c2_contract_new` |
| CP-S2 | NEW: no TAINT pair stores its rows | the start `x.p.$` (mark `*`) is in no C5 image of a pair with the entry mark `markT` (`renderedMark` `RestrictedInitialPolicy.kt:133-135`; IM1). Its rows reach C5 re-keyed by NZ1 (`BlockRunState.kt:921` before `:946-951`): `x.p.$ → …` as `x.p.*/∅ → …`, mark `*`. CURRENT admits that row under the TAINT entry by the FLOW-form clause (`canStoreInitial` `:123-126`); NEW has no such clause (NF1), so C5 drops it. A dropped row is not stored: only the admitted pieces reach `addAdmittedAll` (`retainSummary` `BlockRunState.kt:947-969`), and records persist from the stored summaries (`RecordStore.persist`), so no record either | VERIFIED (code read); `companion_taint_not_in_image`, `x7_taint_only` |
| CP-S3 | a FLOW pair that could store them has its own starts | a FLOW pair whose image holds `x.p.$` has a FLOW entry (mark `*`), which `markSub` admits for the same added fact. At the same path it emits the same companion (one start key); at another path it emits its own primary and companion, which cover the locations it shares with the added fact (C2K per entry) | INFERENCE; C2K PROVED (`c2_contract_new`) |
| CP-S4 | work and events | the callee still runs the companion start and its calls. In B a FLOW fact records the sources it meets; a source that writes the object at `x.p` writes the region of the primary too, so the primary meets it | INFERENCE |

So in NEW, at a TAINT-only entry, the companion is work whose rows reach no store. NF1 removed the FLOW form and the
C5 clause that stored the companion's rows under the TAINT entry, but kept the companion. ES2E5:

```
// producer m(x), two pairs of one TAINT entry pattern ret.[any](markT) (B consumer):
//   (ret.[ro-any](markT), x.*(markT)/∅) ro and (ret.[rw-any](markT), x.g.*(markT)/∅) rw: entryKind = ro ⊔ rw = rw
// consumer k, B: r = m(a); added fact r.g.*(markT)/∅ D (below ret)
CURRENT:    ret.g.*(markT)/∅ D, its FLOW form ret.g.*/∅ N, the companion ret.$ N
NEW (NF1):  ret.g.*(markT)/∅ D, the companion ret.$ N     -- ret.$ N: no pair of m stores its rows (CP-S2)
CP1:        ret.g.*(markT)/∅ D
```

Examples (F). The callee `m(x) { x.f.k = w; return x.f; }`; its demand is one or two pairs from the hand-off (§7). The
write below `x.f` makes a pair at `x.f` `rw`; the other kinds are in CP-E5 and CP-E6. The caller calls `r = m(a)` with
the caller fact `a.f.g.*(markT)/∅` D, so the added fact is `x.f.g.*(markT)/∅` D. The rows of `m`: the primary row
`x.f.g.*(markT)/∅ → ret.g.*(markT)/∅` D and the companion row `x.f.$ → ret.$` N, which C5 sees as
`x.f.*/∅ → ret.*/∅` N (NZ1).

| # | Demand of `m` | Added fact | CURRENT | NEW (NF1, ES1-ES3) | CP1 | The companion row at C5 |
| --- | --- | --- | --- | --- | --- | --- |
| CP-E1 | (`x.f.[rw-any](markT)`, `ret.*(markT)/∅`) rw | `x.f.g.*(markT)/∅` D | `x.f.g.*(markT)/∅` D, `x.f.g.*/∅` N, `x.f.$` N | `x.f.g.*(markT)/∅` D, `x.f.$` N | `x.f.g.*(markT)/∅` D | CURRENT: stored as `x.f.*/∅ → ret.*/∅` N (FLOW-form clause). NEW: dropped. CP1: not made |
| CP-E2 | CP-E1 and the FLOW pair (`x.f.[rw-any]`, `ret.*/∅`) rw | `x.f.g.*(markT)/∅` D | `x.f.g.*(markT)/∅` D, `x.f.g.*/∅` N, `x.f.$` N | `x.f.g.*(markT)/∅` D, `x.f.$` N, `x.f.g.*/∅` N | the same three: the FLOW entry emits `x.f.$` N itself | stored under the FLOW pair: `x.f.*/∅ → ret.*/∅` N (NEW and CP1) |
| CP-E3 | CP-E1 and the FLOW pair (`x.[rw-any]`, `ret.*/∅`) rw | `x.f.g.*(markT)/∅` D | `x.f.g.*(markT)/∅` D, `x.f.g.*/∅` N, `x.f.$` N, `x.f.*/∅` N, `x.$` N | `x.f.g.*(markT)/∅` D, `x.f.$` N, `x.f.*/∅` N, `x.$` N | `x.f.g.*(markT)/∅` D, `x.f.*/∅` N, `x.$` N | NEW: stored under the FLOW pair as `x.f.*/∅ → ret.*/∅` N. CP1: the FLOW start `x.f.*/∅` N makes the same stored row |
| CP-E4 | the FLOW pair (`x.f.[rw-any]`, `ret.*/∅`) rw only | `x.f.g.*(markT)/∅` D | `x.f.g.*/∅` N, `x.f.$` N | the same | the same | stored: `x.f.*/∅ → ret.*/∅` N |
| CP-E5 | (`x.f.[ro-any](markT)`, `ret.*(markT)/∅`) ro | `x.f.g.*(markT)/∅` D | `x.f.g.*(markT)/∅` D, `x.f.g.*/∅` N, `x.f.$` N | none (ES2f) | none | — |
| CP-E6 | (`x.f.[wo-any](markT)`, `ret.*(markT)/∅`) wo | `x.f.g.*(markT)/∅` D | `x.f.g.*(markT)/∅` D, `x.f.g.*/∅` N, `x.f.$` N | `x.f.g.*(markT)/∅` D (ES3b) | the same | — |
| CP-E7 | CP-E1 | `x.f.g.$(markT)` N | `x.f.g.$(markT)` N, `x.f.$` N | the same | `x.f.g.$(markT)` N | as CP-E1 |

The primary row `x.f.g.*(markT)/∅ → ret.g.*(markT)/∅` D is stored under the TAINT pair in CURRENT, NEW and CP1. CP1
changes a start only where a TAINT `[rw-any]` entry has no FLOW entry at the same path (CP-E1, CP-E3, CP-E7). In CP-E3
the FLOW start `x.f.*/∅` N of the FLOW entry above gives the stored row that the companion gave, so nothing is lost.
Lean: `x7_taint_only`, `x7_cp_cases`, `x7_cp_current`.

Proposal CP1: the companion only at an entry with the mark `*` (a FLOW entry).

```
emitAdmissionsNEW(demand, actual, layer) := { primary } ∪ { x.p.$ N  if demand = x.p.[any] with the mark *,
                                                                     and actual is strictly below x.p }
```

| Entry | Below the entry: now (NF1, ES1-ES3) | CP1 |
| --- | --- | --- |
| FLOW `x.p.[ro-any]` (ES1f) | the companion only | the same |
| FLOW `x.p.[wo-any]` (ES3a) | the primary | the same |
| FLOW `x.p.[rw-any]` | the primary and the companion | the same |
| TAINT `x.p.[ro-any](markT)` (ES2f) | none | the same |
| TAINT `x.p.[wo-any](markT)` (ES3b) | the primary | the same |
| TAINT `x.p.[rw-any](markT)` | the primary and the companion `x.p.$` N | **the primary** |

EM1 holds (TAINT below: none ⊆ primary ⊆ primary). R0: fewer starts, no new shape. CP1 changes the TAINT `[rw-any]`
below cell of §4, the NEW cell of ES2E5, the Notation row "companion", and the `rw` sentence of DK1 (FLOW only).
Status: PROPOSED; CP-S3 and CP-S4 are INFERENCE, so it needs the gate (reports, the analysis tests) before it lands.
Lean: `es2e5`, `companion_taint_not_in_image`, `x7_taint_only`, `x7_cp_cases`, `x7_cp_current`.

##### X8 NZE6c: CURRENT none is the gap EA-S5; NEW gives EA1, and the input does not occur

The user: "X8 -- please verify again. The proposal may violate some rule. I can't understand why it is correct to emit
none".

Verified: none is not correct. It is the CURRENT value and it breaks C2K: the added fact `r.*/∅` D holds every
location below `r`, so it shares the region `z.g` with the entry, and no start holds that region. This is the CURRENT
gap EA-S5 (§4.4; VECTOR `c2_contract_current_gap`), the gap that EA1 closes. The round-34 table put the CURRENT none in
the "Proposed" column next to the NEW value, which read as a proposal of none. The trace:

```
// m(x): ret = x.f; ret.g = w;     F; the TAINT start x.*(markT)/∅ D (DS1) at an x.[rw-any](markT) entry,
//   CURRENT also its FLOW form x.*/∅ N; the pair exit of m is ret.$(markT)
// callee n(z): an F pair with the entry z.g.[rw-any] (a hand-off, §7)
// caller k:  r = m(p);  n(r);     the caller facts p.*/∅ N (FLOW) and p.*(markT)/∅ D (TAINT)
```

| Step | CURRENT | NEW |
| --- | --- | --- |
| `m`'s rows at the exit `ret.$(markT)` | the FLOW-form row `x.*/∅ → ret.[rw-any]` D restricted to `ret.$` D, then NZ4: `x.*/∅ → ret.*/∅` D (NZE6); the TAINT row `x.*(markT)/∅ → ret.$(markT)` D (NZE8) | no FLOW form (NF1): the TAINT row only (NZE8) |
| the caller facts after `r = m(p);` | `r.*/∅` D from `p.*/∅` N (a FLOW D STAR fact made by a widening, NZE6a); `r.$(markT)` D from `p.*(markT)/∅` D | `r.$(markT)` D (`nze6c_new`); `p.*/∅` N has no FLOW row to read: the TAINT entry does not admit the mark `*` (`markSub`), and NF1 removes the FLOW-form start that CURRENT shares with it (NZE6a) |
| C2 at `n(r);` for `r.*/∅` D | none (`:53-61`): breaks C2K (EA-S5) | does not occur (NZ-R1); with this input EA1 gives `z.*/∅` N, which covers `z.g` (EA-S1) and which the caller reads (EA-S2) |
| C2 at `n(r);` for `r.$(markT)` D | none | none (EA1e; `:53` needs `[any]` or `[any-taint]`): C2K holds, since the `$` fact holds only the root of `r`, which is not in the region `z.g` |

The user (round 36): "X8 -- add examples". The examples EX8-1-EX8-9 are in F. The callee `n(z)` has the FLOW pair
(`z.g.[rw-any]`, `ret.*/∅`) rw, unless the row says otherwise; the call is `n(r)`, and the added fact is the caller fact
of `r` bound to `z`. C2K needs a start for every location that the added fact and the region `z.g` share.

| # | Demand of the callee | Added fact | CURRENT | NEW | Why (C2K) |
| --- | --- | --- | --- | --- | --- |
| EX8-1 | (`z.g.[rw-any]`, `ret.*/∅`) | `z.*/∅` N | none: C2K fails (EA-S5) | `z.*/∅` N (EA1). Its row `z.*/∅ → ret.*/∅` N is stored under the pair (IA1); CURRENT would drop it (EAD4) | the added fact holds `z.g` |
| EX8-2 | the same | `z.*/{h}` N | none | `z.*/∅` N (EA1: `{h}` admits `g`) | the added fact holds `z.g` |
| EX8-3 | the same | `z.*/{g}` N | none | none | the added fact excludes `g`: it holds no location of `z.g` |
| EX8-4 | the same | `z.$` N | none | none | a `$` fact holds only the root of `z`, which is not in `z.g` |
| EX8-5 | the same | `z.$(markT)` D | none | none | the same; this is the NEW input `r.$(markT)` D of the trace above |
| EX8-6 | the same | `z.[rw-any]` D | `z.g.*/∅` N | `z.g.*/∅` N (`:53-61`) | an `[any]` added fact gets the start at the entry |
| EX8-7 | the same | `z.*(markT)/∅` D | none | `z.*/∅` N (EA1; the FLOW entry binds the mark `*`) | the added fact holds `z.g` |
| EX8-8 | (`z.g.[rw-any](markT)`, `ret.*(markT)/∅`) rw | `z.*(markT)/∅` D | none | `z.*(markT)/∅` D (EA1, DS1) | the added fact holds `z.g` |
| EX8-9 | (`z.g.[rw-any]`, `ret.*/∅`) and (`z.h.[rw-any]`, `y.*/∅`) | `z.*/∅` N | none | one start `z.*/∅` N for both entries (EA1g) | the added fact holds `z.g` and `z.h` |
| EX8-10 | B: `m3`'s pair (`ret.f.[ro-any]`, `y.*/∅`) ro | `ret.*/∅` N at `r = m3(a)` | none: a true route is lost (below) | `ret.*/∅` N; its row `ret.*/∅ → y.h.[ro-any]` D is stored (IA1) | the added fact holds `ret.f` |

EX8-10 is EAE1 (§4.4), MEASURED on the CURRENT engine and on the proto:

```
m3(y) { ret = new Obj(); t = y.h; ret.f = t; return ret; }   // B pair of m3: (ret.f.[ro-any], y.*/∅) ro
k3(a) { r = m3(a); w = new Obj(); w.f = r; return w; }       // B run 2: the added fact r.*/∅ N is above ret.f
entry3() { a.h.q = src(); x = k3(a); sink(x); }               // the true route a.h.q → x.f.f.q
CURRENT: no start at r = m3(a): no SOURCE_HIT; F run 3 has no D row (NO_DEMAND_EDGE); the report is empty
NEW:     the start ret.*/∅ N, the row ret.*/∅ → y.h.[ro-any] D; SOURCE_HIT at a.h.q = src(); F run 5 confirms the route
```

Lean: `x8_above_cases`, `x8_current_and_rows`.

Execution, one path: `p = o1`, `o1.f = o2`, `w = v3` → `r = o2`, `o2.g = v3`. `r.g` holds `w`, not a value of `p`: the
CURRENT loss costs no route here, because the D STAR fact `r.*/∅` is itself a false identity claim (NZE6); with
another callee in place of `m` (EAE1) the same none loses a true route.

Proposal (revised): NZE6c: "Result: CURRENT" → "no start (`RestrictedInitialPolicy.kt:53-61`): the gap EA-S5, C2K
fails; from `r.[any]` D: `z.g.*/∅`"; "Result: NEW" → "no `r.*/∅` D input (NZ-R1): the same code gives `r.$(markT)` D,
which gets no start, as C2K allows (EA1e); for an `r.*/∅` D input EA1 gives `z.*/∅` N (§4.4)"; Class → "CURRENT: the
gap EA-S5. NEW: no NZ4 input (NZ-R1), and EA1 closes the gap for a STAR added fact". Lean: `nze6c`, `nze6c_new`.

#### Spec header, VERIFIED changes (round 36 form)

(`entryExcl`, §4.5). History

#### Spec header, In short, last sentence (round 36 form)

(EE1, §4.5); the C5 exit-depth cut gives the CT kinds (NZ5c, §5.1). Open: the engine issue G1 (§10); X3 (INV-F$),
X7 (CP1), X8 (§11.2, with examples).

#### Spec Notation, row companion (round 36 form)

| companion | the start `x.p.$` N (mark `*`) that C2 adds for an added fact strictly below an `[any]` entry `x.p.[kind]` (`RestrictedInitialPolicy.kt:80-84`); none below a `[wo-any]` entry (ES3) |

#### Spec §4 blurb, NF1 sentence (round 36 form)

`entryKind` (§7.3, PD5), and below a STAR entry, where it reads `entryExcl` (EE1, §4.5). It gives no FLOW form (NF1); the run-2 static carry gives the FLOW start of a static value

#### Spec §4 blurb, EA1 sentence (round 36 form)

and the intersection admits it (IA1-IA4, §5.2). One function for F and B:

#### Spec §4 law table, C2K row, exceptions (round 36 form)

and two CURRENT cells: a FLOW `$` entry takes no `[any]` added fact (`:22`), and a STAR entry gives a start below it in run 2 only (`:43`). ap.md §6.3 states only the literal cover (B25) | `c2_contract_new`; VECTOR `c2_contract_current_gap`: CURRENT misses it for a STAR added fact above an entry (EA-S5) |

#### Spec §4 law table, DK1 row, wo/rw part (round 36 form)

`wo`: the start at the first field end covers the added fact (E3-S1), and the companion never stands alone (E3-S2). `rw`: E3-S1 and E3-S2 alone would allow dropping the companion, but EM1 keeps it | `every_kind_allows_full_conn`, `c2_contract_new` |

#### Spec §4 law table, IM1 row (round 36 form)

| IM1 | C5 admits its starts | every NEW start with the entry mark is in the NEW C5 image (§5.2). The mark-`*` companion of a TAINT entry is in no image of that entry (`renderedMark`); its rows reach C5 re-keyed (NZ1) as `x.p.*/∅ → …`, which CURRENT admits under the TAINT entry by the FLOW-form clause (`:123-126`) and NEW does not (NF1): in NEW they bind only to a FLOW pair (§11.2 X7) | `emit_in_image_new`, `companion_taint_not_in_image`, `x7_taint_only` |

#### Spec §4 FLOW equal-path matrix, `[any]` row, `x.$` cell (round 36 form)

| `a.[ro-any]`, `a.[wo-any]`, `a.[rw-any]` (D) | none (`:22`) | `x.*/∅` N → **`x.$` N** (ES1c)

#### Spec §4 FLOW position table, above `[any]` row (round 36 form)

| above: added fact at `x`, tail `[any]` or `[any-taint]` that admits `first(p)` (`:53-61`) | `[any]`: `x.p.*/∅` → **`x.p.$` N**; `[any-taint]/excl`: must start `x.p.[any-taint]/∅` → **`x.p.$` N** (ES1e) | `[any]`: `x.p.*/∅`; `[any-taint]/excl`: must start `x.p.[any-taint]/∅` | `[any]`: `x.p.*/∅`; `[any-taint]/excl`: must start `x.p.[any-taint]/∅` | `x.p.$` | `x.p.$` |

#### Spec §4 TAINT position table, below row, `[rw-any](markT)` cell (round 36 form)

`x.p.f.*(markT)/∅` D and its FLOW form `x.p.f.*/∅` N, or `x.p.f.$(markT)`; the companion `x.p.$` N → **the same without the FLOW form** (NF1)

#### Spec §4 NF1 paragraph (round 36 form)

`emitAdmissions` returns the primary and the companion only, and `canStoreInitial` has no FLOW-form clause: a FLOW start
is admitted only under a FLOW entry.

#### Spec §4 NF1 block, emitAdmissionsNEW (round 36 form)

emitAdmissionsNEW(demand, actual, layer) := { primary } ∪ { x.p.$ N  if demand = x.p.[any] and actual is strictly below x.p }

#### Spec §4.2 ES2E5 row (round 36 form)

| B: `r = m(a);`, `r.g.*(markT)/∅` D | CURRENT | CURRENT: `entryKind = rw` | — |

#### Spec §4.3 heading (round 36 form)

### 4.3 No `$` companion at a `[wo-any]` entry (ES3)

#### Spec §4.3 blurb, last sentence (round 36 form)

`[wo-any]` entry: sound (E3-S1, E3-S2). These two steps do not read the kind, but an `[rw-any]` entry keeps the
companion, so that the starts grow with the kind (EM1, §4).

#### Spec §5.1 NZE6c row (round 36 form)

| NZE6c | `n(r);` with the callee entry `z.g.[any]` (below the added fact) | `r.*/∅` D (CURRENT); the `$` D edge would give `r.[any]` D (`normalize` `Reference.kt:375-377`, LD1) | no start: a STAR added fact above the entry gives none (`RestrictedInitialPolicy.kt:53-61`); from `r.[any]` D: `z.g.*/∅` | same | CURRENT shape difference: the flow of `r.g` into `n` may be lost; not traced whether another start serves it. NEW: no NZ4 input (NZ-R1) |

#### Spec §8.5 DV-E row, first part (round 36 form)

and below it no start (ES2) or the companion `x.p.$` N only (ES1). At a `[wo-any]` entry ES3 drops the companion below the entry.

#### Spec §8.5 DV-E row, steps (round 36 form)

ES-S2..S5 (ES1) and E3-S3, E3-S4 (ES3);

#### Spec §8.5 DV-E row, gate (round 36 form)

| a gate before they land (ESD3, E3D3); ES2: §4.2.2 with EA1 |

#### Spec §8.1 emission row (round 36 form)

| equal, except ES1-ES3 (DV-E), NF1 (DV-F),

#### Spec §8.1 semantic scope (round 36 form)

the C2 rules ES1, ES2 and
ES3 (DV-E),

#### Spec §11 emission table, C5 image row (round 36 form)

| the C5 image (IM1, IA1, IA3) | `primary_image`, `emit_in_image_new`, `companion_taint_not_in_image`, `image_cur_lookup`, `image_new_around`; vectors `ea1_not_in_current_image`, `ea1_lookup_prefixes_misses` |

#### Spec §11.1 differences lead (round 36 form)

The checks gave these differences (round 33). Round 35 applied X1, X2, X4 (as EE1), X5, X6, X9 and X10, and the
theorems state the spec value; X3, X7 and X8 stay OPEN (the theorem states the computed value, and §11.2 the revised
proposal):

#### Spec §11.1 X3 status (round 36 form)

| `flow_above_any` | OPEN: none breaks C2K; the entry does not occur in a run (§11.2) |

#### Spec §11.1 X7 status (round 36 form)

| `es2e5` | OPEN: the companion of a TAINT entry (§11.2, CP1) |

#### Spec §11.1 X8 status (round 36 form)

| `nze6c`, `nze6c_new` | OPEN: CURRENT none is the gap EA-S5 (§11.2) |

#### Spec §11.1 checked list (round 36 form)

the
§11.2 examples (XF2-XF7, CP-E1-CP-E7, EX8-1-EX8-10), and the tree form

### 10.16 Text moved out of the spec (round 38, 6 Dec 2026)

Blurb: round 38 made the executable model follow the engine path and checked the remaining examples (§3); the spec
§11.1 lead, its parts table and its checked list were replaced. The block below is the spec text before round 38, word
for word; the heading is one level down.

#### Spec §11.1 lead, parts table and checked list (round 37 form)

#### 11.1 The executable operations and the example checks

`spec/lean/ApSpec/AnyKindsOps.lean` (definitions only) is an executable model of the engine facts and of the three
operations, each in a CURRENT form (a transcription of `Reference.kt`, `RestrictedInitialPolicy.kt`,
`AdmittedInitial.kt`, `FlowSummaryNormalization.kt`, `Demand.kt`, `DemandStore.offerDataPair`, `guidancePattern`) and a
NEW form (the rules of this spec, computed on top of the CURRENT shape of `forget` of the inputs):

| Part | Lean |
| --- | --- |
| a fact leaf: base (variable, static, ZERO), path (field, `[*]`, class), tail (`$`, `*`, `[any]` with its kind, `[any-taint]`), mark (`*∖X` or concrete), exclusion, layer | `Pat`, `Fact`; a summary edge `Row`, a demand pair `Pair` (entry, exit, pair kind) |
| the engine trees: `Reach`, `FlowTree` (exclusion, mark exclusion, tail), `TaintTree` (`exact`/`any` marks per node, `anyTail`, protection class); the kind of each `[any]` leaf | `Facts`, `Facts.leafFacts` (`leafViews`), `Facts.wf` (the `init` checks), `GroupKey`, `factsOf`, `mergeFacts` (`mergeAddDelta`), `packFacts` (NZ5) |
| 1. initial emission: demand entry + added fact → starts (C2, §4, §4.4, §4.5, §7.4) | `c2Cur` (`emit`, `emitAdmissions`, `admissionLayer`, `canEmitInitial`); `c2New` (EA1, EE1, ES1-ES3, NF1, the entry kind), `carryEntryNew` (SC1) |
| 2. summary intersection: raw row + demand pairs → published rows, and the store (C5, §5, §5.1, §5.2, §6) | `publishCur` (NZ1, `lookupPrefixes`, `canStoreInitial`, `restrictConclusionOnly`, NZ4, the exit-depth cut); `publishNew` (IA1 `aboveImage`, IA3 `around`, `restrictNew`, `limitNew` with `cutKind`: NZ5c), `publishFactsNew` (trees); `storeCur`, `storeNew` (the lift, LJ2) |
| 3. summary application: caller fact + row → results (§2) | `applyCur` (`satisfies`, `concat`, `normalize`), `applyNew` (`callKind` with `moveKind`, the key rule), `atCall`; record views `viewNew` |

`spec/lean/ApSpec/AnyKindsOpsExamples.lean` checks the examples of this spec by `decide` (135 theorems): the §4
matrices (FLOW and TAINT columns, at, above, below, apart, run 2), ES1-ES3, EA1, EAV1, EE1, MA1-MA5, VK, SC1, CA1-CA20,
CA14-CA14c, MV1-MV9, K1-K13,
RV1-RV2, the §5 cells, RF1-RF2, NZ1-NZ6, NZ5c (C5C1-C5C7), LX, NZE, IAE1-IAE3, LF, ST1-ST11, SB3, DV-N2, XR1/HN, the §9 rows, XF2-XF7
(§4.6), CP-E1-CP-E7 (§4.3.1), EAC1-EAC10 (§4.4), and the tree form (`trees_*`). Not checked: the §1 and §3 statements (relation level: `AnyKinds.lean`), run-1 services (S1, S2,
W3), the hand-off rows DC, HN, PD beyond `guidancePattern`, the MEASURED traces, MA6, E3, E14, and the native-record
residual lane of DS12/MD6 (not in `satisfies`).

#### Spec header, the example checks (round 37 form)

their example checks `ApSpec.AnyKindsOpsExamples` (135 theorems, §11.1); `lake build` passes; axioms: `propext`,

### 10.17 Text moved out of the spec (round 39, 6 Dec 2026)

Blurb: round 39 applied Y1 (MD6, DS12), Y3 (the read, §2) and Y4 (EX1) and closed Y2 (§3). The blocks below are the
spec text before round 39, word for word.

#### Spec §2 blurb (round 38 form)

Blurb: a callee row applied to a caller fact at a call; the kind of the result is the maximal sound kind of the
composition. The key rule (§2.3) is the only NEW rule of summary application; the NEW C2 rules are in §4.

#### Spec §2.1, the TAINT `$` caller fact (round 38 form)

In a restricted run it reads a STAR row by `overlap`
(`satisfies` `Reference.kt:197-198`).

#### Spec §2.1, a STAR added fact (round 38 form)

direction (`SAVED_OPPOSITE`, `satisfies` `Reference.kt:189-191`).

#### Spec §2.1 CA3, Caller fact (round 38 form)

(`SAVED_OPPOSITE` reads it, `satisfies` `Reference.kt:189-191`)

#### Spec §2.1 MV9, row (round 38 form)

(`SAVED_OPPOSITE`, `satisfies` `Reference.kt:189-191`; `revEdge`)

#### Spec §2.3 keyRule block, the read line (round 38 form)

  the added fact reads the row                                            -- CURRENT: satisfies, overlap

#### Spec §4 law table, RD1 (round 38 form)

(`satisfies`: a STAR or `$` caller fact reads premises at or above it, a MAY or MUST caller fact every premise on its path)

#### Spec §4.2 E2-S2 (round 38 form)

(`satisfies`: a concrete mark satisfies a `*` premise, `markSub(*, markT)` `Reference.kt:39`)

#### Spec §4.4 blurb, the read (round 38 form)

(§2.1, `satisfies` `Reference.kt:189-191`, CA13)

#### Spec §4.4 EA-S2 (round 38 form)

so the STAR-at-STAR clause of `satisfies` reads its rows (`Reference.kt:192-193`)

#### Spec §4.4 EAD2 (round 38 form)

unchanged: `satisfies`, `callKind` and CA13 hold

#### Spec §7.4 SC-C4 (round 38 form)

(`satisfies`, `markSub(*, markT)` `Reference.kt:39`)

#### Spec K.2 MD6 row (round 38 form)

| MD6 | restricted F | `r = m(a);` | `a.[any-taint](markT)/{g}` N; saved must record `x.[any-taint]/∅ → ret.[any-taint]/∅` N of `m` | `r.[any-taint](markT)/∅` D | widened: the input is not inside the record premise (`a.g` excluded), so `r` can hold an untainted part | `nativeRecordLanes` `LocalRelationApplication.kt:21-29` (the residual lane), `toDemand` `RunMethodCallServices.kt:623-629` (DS12) |

#### Spec K.2 DS12 row, example (round 38 form)

the caller fact is not inside the record premise, so its lane is demoted: `r.[any-taint](markT)` D (INFERENCE) |

#### Spec §4 EX1 row (round 38 form)

| EX1 | the demand entry or the added fact is over the field limit | none | `fitsBudget` `:20` |

#### Spec §11.1 differences lead (round 38 form)

The precision checks of round 38 gave these differences. Every theorem states the computed value; the spec rows stay
as they are until a fix is named:

#### Spec §11.1 Y1 status (round 38 form)

| OPEN: proposal: MD6 takes the TAINT record of DS12; DS12 VERIFIED in the model |

#### Spec §11.1 Y2 status (round 38 form)

| OPEN: proposal: §2.2 and DS4 name the run-1 exception |

#### Spec §11.1 Y3 status (round 38 form)

| OPEN: proposal: §2 names `satisfyingPart` as the read, with (a) and (b) |

#### Spec §11.1 Y4 status (round 38 form)

| OPEN: proposal: EX1 keeps the entry part; the added fact part reads "cut first, then as its `[any]` D form" |

#### Spec Spec header, the example checks (round 38 form)

their example checks `ApSpec.AnyKindsOpsExamples` (153 theorems; the open differences Y1-Y4, §11.1); `lake build`
passes;

#### Spec Spec header, VERIFIED changes (round 38 form)

(`entryExcl`, §4.5); round 37 by X7 (the Notation row "companion": CP1, §4.3.1).

### 10.18 Text moved out of the spec (round 40, 6 Dec 2026)

Blurb: round 40 put the kind into the fact, applied Q-A and Q-B to the store (§6), closed B8 and B17 and removed the
cover lift. The blocks below are the spec text before round 40, word for word.

#### Spec K.4 blurb (round 39 form)

Blurb: two derivations at one position give one row; its kind is the conservative join. A row that covers
another row joins the lifted kind of the covered row (§6), and every change is re-delivered.

#### Spec K.4 code block (round 39 form)

re-delivery on every change (ro → rw, wo → rw)            -- caller kinds made from the row decay too
cover: coveringKind := coveringKind ⊔ lift(coveredKind)   -- a cover joins like an equal position (§6)

#### Spec K.4 theorem row liftBelow (round 39 form)

| `liftBelow_sound`, `liftBelow_ro_vector`, `cover_join_sound` | the lift of a covered row below: `wo → wo`, `ro → rw`, `rw → rw`; the joined kind holds on the covering and the covered derivations |

#### Spec §6 (round 39 form)

## 6. Summary storage: subsumption

Blurb: the `FlowGroup` law of CURRENT decides on positions; at an equal position the kinds join (K.4); a cover joins the
lifted kind of the covered row into the covering row. The same law in F and B.

```
insertNEW(store, row) :=
  if a stored row has position(row)   then that row gets kind(stored) ⊔ kind(row)                  -- no new row
  else if stored rows cover row       then row is dropped (CURRENT);
                                           each covering row gets kind(stored) ⊔ lift(row)           -- NEW
  else row :: (store without the rows that row covers) (CURRENT);
       row gets kind(row) ⊔ ⨆ lift(covered)                                                         -- NEW
a partly covered row: the covered part lifts into the covering row; the stored rest keeps kind(row)
positions(insertNEW(store, row)) = insertCURRENT(positions(store), position(row))   -- insert_forget, insertLift_forget
a change of a stored kind (ro → rw, wo → rw): one re-delivery to the callers of the row (K.4, DV1)
```

`lift(covered)` is the kind that the flows of the covered row give on the region of the covering row (same premise and
layer; the covering row excludes no mark that the covered row keeps). A kind is a claim on each derivation of a row
(K.4), and the covered derivation is then a derivation of the covering row.

| # | Covered row | Position | `lift` | Why | Lean |
| --- | --- | --- | --- | --- | --- |
| LF1 | `x.*/∅ → ret.f.[wo-any]` D | below | `wo` | a wider region keeps `wo` | `liftBelow_sound` (`cut_keeps_wo`) |
| LF2 | `x.*/∅ → ret.f.[ro-any]` D | below | `rw` | in this derivation `ret.g` has no source (not `ro`); an `ro` row claims no `wo` | `liftBelow_ro_vector`, `sub_read_not_wo` |
| LF3 | `x.*/∅ → ret.f.[rw-any]` D | below | `rw` | no claim | `rw_holds` |
| LF4 | `x.*(markT)/∅ → ret.f.*(markT)/factExcl` D (identity, DS1) | below | `wo` if `factExcl ⊆ premiseExcl` (every premise location lands below `ret.f`), else `rw` | as the cuts CT1, CT2 | `cut_star_wo`, `cut_not_ro`, `cut_star_exclusion_not_wo` |
| LF5 | `x.*(markT)/∅ → ret.*(markT)/factExcl` D (identity) | at, tail `*` | `factExcl = ∅`: `ro` and `wo` both hold, so the covering kind stays; `factExcl ≠ ∅`: `rw` | identity on `Inst(factExcl)`: an excluded location has no source, and its premise location has no target | `start_identity`, `ro_region_widen_vector`, `cut_star_exclusion_not_wo` |
| LF6 | `a.*/∅ → ret.*/∅` D, FLOW (an NZ4 output) | at or below | — | does not occur in NEW (NZ-R1) | — |
| LF7 | `x.*(markT)/∅ → ret.$(markT)` D | at | `rw` | one premise location (CT6') | `exact_target_not_ro`, `exact_target_not_wo` |
| LF8 | `x.*(markT)/∅ → ret.[any-taint](markS)/∅` D (MD1-MD7) | at or below | `rw` | a D must fact is a may fact (K.2) | `rw_holds` |
| LF9 | `x.*/∅ → ret.[ro-any]∖{markA}` D, under `x.*/∅ → ret.[ro-any]` D | at | `rw` | for `markA` the covered derivation has no flow | `empty_conn_rw` |

| # | Dir | Stored row | New row | After: OLD | After: NEW | Label, reason |
| --- | --- | --- | --- | --- | --- | --- |
| ST1 | F, B | `x.*/∅ → ret.[ro-any]` D | `x.*/∅ → ret.[ro-any]` D (a second derivation) | one row `x.*/∅ → ret.[any]` D | one row `x.*/∅ → ret.[ro-any]` D | CHANGED |
| ST2 | F, B | `x.*/∅ → ret.[ro-any]` D | `x.*/∅ → ret.[rw-any]` D; `x.*/∅ → ret.[wo-any]` D | one row `x.*/∅ → ret.[any]` D | one row `x.*/∅ → ret.[rw-any]` D | CHANGED; DV1: one re-delivery (`changes_le_one`) |
| ST3 | F, B | `x.*/∅ → ret.[rw-any]` D | `x.*/∅ → ret.[ro-any]` D; `x.*/∅ → ret.[wo-any]` D; `x.*/∅ → ret.[rw-any]` D | one row `x.*/∅ → ret.[any]` D | one row `x.*/∅ → ret.[rw-any]` D | CHANGED, no re-delivery |
| ST4 | F, B | `x.*/∅ → ret.[wo-any]` D | `x.*/∅ → ret.[wo-any]` D | one row `x.*/∅ → ret.[any]` D | one row `x.*/∅ → ret.[wo-any]` D | CHANGED |
| ST5 | F, B | `x.*/∅ → ret.[wo-any]` D | `x.*/∅ → ret.[ro-any]` D; `x.*/∅ → ret.[rw-any]` D | one row `x.*/∅ → ret.[any]` D | one row `x.*/∅ → ret.[rw-any]` D | CHANGED; DV1: one re-delivery, as ST2 |
| ST6 | F, B | `x.*/∅ → ret.[ro-any]` D | `x.*/∅ → ret.f.[rw-any]` D (below, same layer) | new row dropped | new row dropped; the stored row becomes `x.*/∅ → ret.[rw-any]` D (`ro ⊔ lift(rw)`) | CHANGED (LF3); DV1: one re-delivery (`cover_join_sound`) |
| ST6a | F, B | `x.*/∅ → ret.[ro-any]` D | `x.*/∅ → ret.f.[ro-any]` D (below) | new row dropped | new row dropped; the stored row becomes `x.*/∅ → ret.[rw-any]` D (`ro ⊔ lift(ro)`, `lift(ro) = rw`) | CHANGED (LF2); DV1 |
| ST6b | F, B | `x.*/∅ → ret.[wo-any]` D | `x.*/∅ → ret.f.[wo-any]` D (below) | new row dropped | new row dropped; the stored row stays `x.*/∅ → ret.[wo-any]` D | CHANGED (LF1) |
| ST6c | F, B | `x.*/∅ → ret.[ro-any]` D | `x.*/∅ → ret.f.[wo-any]` D (below) | new row dropped | new row dropped; the stored row becomes `x.*/∅ → ret.[rw-any]` D (`ro ⊔ wo`) | CHANGED (LF1); DV1 |
| ST6d | F, B | `x.*/∅ → ret.[rw-any]` D | `x.*/∅ → ret.f.[ro-any]` D; `x.*/∅ → ret.f.[wo-any]` D; `x.*/∅ → ret.f.[rw-any]` D | new row dropped | new row dropped; the stored row stays `x.*/∅ → ret.[rw-any]` D | CURRENT kind (`Kind.join_rw`) |
| ST7 | F, B | `x.*/∅ → ret.f.[rw-any]` D | `x.*/∅ → ret.[ro-any]` D (above) | stored removed, new added | stored removed; the new row is stored as `x.*/∅ → ret.[rw-any]` D (`ro ⊔ lift(rw)`) | CHANGED (LF3); no re-delivery: a new row |
| ST7a | F, B | `x.*/∅ → ret.f.[wo-any]` D | `x.*/∅ → ret.[wo-any]` D (above) | stored removed, new added | stored removed; the new row is stored as `x.*/∅ → ret.[wo-any]` D | CHANGED (LF1) |
| ST7b | F, B | `x.*/∅ → ret.f.[wo-any]` D | `x.*/∅ → ret.[ro-any]` D (above) | stored removed, new added | stored removed; the new row is stored as `x.*/∅ → ret.[rw-any]` D (`ro ⊔ wo`) | CHANGED (LF1) |
| ST8 | F, B | `x.*/∅ → ret.*/∅` N | `x.*/∅ → ret.[ro-any]` D | two rows (layers differ) | same | CURRENT (`O1FlowStar.star_not_cover_may`) |
| ST9 | F, B | `x.*(markT)/∅ → ret.[rw-any](markT)` D | `x.*(markT)/∅ → ret.*(markT)/∅` D; `x.*(markT)/∅ → ret.f.*(markT)/∅` D (TAINT; in run 1 also FLOW, DS4, DS5) | the `[any]` row covers it | the `[any]` row covers it; it stays `[rw-any]` | CURRENT kind |
| ST9a | F, B | `x.*(markT)/∅ → ret.[ro-any](markT)` D | `x.*(markT)/∅ → ret.f.*(markT)/∅` D (TAINT identity, below) | the `[any]` row covers it | the stored row becomes `x.*(markT)/∅ → ret.[rw-any](markT)` D (`ro ⊔ wo`) | CHANGED (LF4); DV1 |
| ST10 | F, B | `x.*/∅ → ret.[ro-any]∖{markA}` D | `x.*/∅ → ret.[ro-any]∖{markB}` D (one root and tail, other mark exclusions) | one row `x.*/∅ → ret.[any]` D: the mark exclusions intersect (`FlowGroup.insert` `Groups.kt:37-49`) | one row `x.*/∅ → ret.[rw-any]` D | CHANGED (LF9: each derivation loses a mark); DV1 |
| ST11 | F, B | `x.*/∅ → ret.[ro-any]` D | `x.*/∅ → ret.[ro-any]∖{markA}` D (at, more excluded marks) | new row dropped | new row dropped; the stored row becomes `x.*/∅ → ret.[rw-any]` D | CHANGED (LF9); DV1 |

PROVED: `insert_forget`, `insert_count`, `insertLift_forget`, `insertLift_count` (positions and counts are CURRENT),
`cover_join_sound` (the joined kind holds on the covering and on the covered derivations), `changes_le_one` (a lift is a
join, so a row still changes once at most). Vectors: `proto_store_grows`, `proto_store_order_dependent`.
Re-delivery: DV1 (§8.5).

Where else a cover meets kinds (VERIFIED in code):

| # | Site | What covers what | NEW |
| --- | --- | --- | --- |
| LJ1 | `FlowGroup.subtractSubsumed` `Groups.kt:183`, `compactPacket` `:163`, `canonicalize` `:86` | a FLOW `[any]` leaf covers leaves at or below it (same layer, mark exclusion ⊆) | lift-join: ST6-ST7b, ST11 |
| LJ2 | `FlowGroup.insert` `Groups.kt:37-49` | two FLOW trees with one root and tail and other mark exclusions: one tree with the intersection | lift-join: ST10 (`rw`) |
| LJ3 | `TaintGroup.canonicalize` `Groups.kt:285`, `subtractSubsumed` `:372` | a TAINT `[any]` leaf covers `$`, `*`, `[any-taint]` and `[any]` leaves at or below | lift-join: ST9, ST9a (LF4-LF8) |
| LJ4 | `removeFlowCovered` `FlowBackedCoverage.kt:39-56` via `FlowBackedSummaries.normalize` `:136-149` | the FLOW `[any]` row of the FLOW form of a premise covers TAINT `[any](markT)` leaves of the TAINT premise at or below (`flowInitialForCoverage` `:7-13`: the same locations) | lift-join into the FLOW row; which stores use it (`replaceCovered`) is not traced (B17). NF1: it acts only where a FLOW start of the same path runs (a FLOW pair, the static carry); CURRENT gives one next to every TAINT STAR start (NF1e) |
| LJ5 | `removeAlignedFlowCovered` `AlignedFlowRelations.kt:26-40` | N STAR rows only | no `[any]`: no kind |
| LJ6 | `mergeMustOverlap` `Groups.kt:142`, `promotion` `:105`, `mergeSpanExclusions` `:323` | `[any-taint]` and STAR leaves only | no `[any]`: no kind |
| LJ7 | `mergeAddDelta` in `packRestrictedSelections` `Demand.kt:128-130`, `finalMembershipPart` `AlignedFlowRelations.kt:44-65` | a union at equal positions, no cover | join (K.4; NZ5) |
| LJ8 | H1S, `subsumeTaintLane` `Groups.kt:398` via `HandoffLaneNormalization` `:11-46` | TAINT rows of one lane lose covered coordinates at the hand-off; no merge | lift-join into the pair kind of the covering row (§7.3, PD3) |
| LJ9 | HZ, `crossLayerRemaining` `CrossLayerCover.kt:21-62` | N rows cover D leaves of the same premise | none: the covered D part leaves the hand-off; the N row is not handed off (HS1) |
| LJ10 | records (`RecordStore`) | N must records | no `[any]`: no kind |

#### Spec §7.1 HS3 (round 39 form)

| positions | same: reads `forget`; the covering row gets `kind ⊔ lift(covered)` before its pairs are made (LJ8, PD3) | `handoff_forget`, `cover_join_sound` |

#### Spec §7.1 HS4 (round 39 form)

| HS4 | rows of one key in one store | §6 | one row | one row; kinds join (K.4); a cover lift-joins (§6) | `insert_forget`, `insertLift_forget` |

#### Spec §7.3 PD3 (round 39 form)

| PD3 | H1S `HandoffLaneNormalization` (before projection) | a TAINT row covers another row of its lane | the covering row gets `kind ⊔ lift(covered)` (LJ8) | `x.*(markT)/∅ → ret.[ro-any](markT)` D covers `x.*(markT)/∅ → ret.f.*(markT)/∅` D: pair kind `rw` (LF4) |

#### Spec §8.1 storage row (round 39 form)

| storage (§6) | F, B | equal | equal (DV1: one more delivery per change of a stored kind, also by a cover lift) | none | `insert_forget`, `insert_count`, `insertLift_forget`, `insertLift_count`, `changes_le_one` |

#### Spec §8.1 semantic scope (round 39 form)

ES3 and CP1 (DV-E), NF1 (DV-F), the static carry SC1 (DV-S), EA1 with IA1-IA4 (DV-A), EE1 (§4.5) and CL10 (DV5). Unchanged: paths, tails, exclusions and layers of every other result; premise
matching; sources, sinks, marks, mark checks; restriction (except IA1 and IA3 for the EA1 start, DV-A); hand-off form (a pair carries a payload, §7.3) and saved
records; equality, hash, deduplication, FL+1 caps, run order.

#### Spec §8.1 hidden-change equality row (round 39 form)

| data-class equality and hash | the kind is outside `equals`, `hashCode`, `FlowGroup` and hand-off keys; with it inside, one position splits into a row per kind (`proto_store_grows`) |

#### Spec §8.1 hidden-change new events (round 39 form)

| new events | DV1: at most one re-delivery per row (`changes_le_one`), on every change of a stored kind (`ro → rw`, `wo → rw`), also by a cover lift (§6) |

#### Spec §8.2 carriers (round 39 form)

Carriers: the kind is a payload of an `[any]` fact, a row leaf, a record, a view and a demand pair (§7.3). It is not in
equality, hash, `FlowGroup`, `DemandPattern` or hand-off keys (B8, B15); patterns have no kind (PD7). The default `[any]`
tails of D FLOW leaves (`ApOut.kt:27,34`, `Conclusions.kt:25,77,85`, `ApManager.kt:147,151`, `DiagonalDelta.kt:17`) carry
the kind of the leaf; they are not a kind source.

#### Spec §8.2 wo carried (round 39 form)

Carried by moves, the
store join (`wo ⊔ wo = wo`), the cover lift (LF1), the restriction at or below the exit (§5), records, prepared programs
and demand pairs (§7.3).

#### Spec §8.5 DV1 (round 39 form)

| DV1 | Kind decay (conservative join): when a join or a cover lift changes a stored kind, the row is delivered again to the callers that applied it. `ro → rw` (ST2, ST6, ST6a, ST6c, ST9a, ST10, ST11): there the key rule no longer fires, so they get the D reply; the produced fact of the first delivery stays (sound on its derivation), so such a caller has one fact more than CURRENT. `wo → rw` (ST5, as ST2): the caller kinds made from the row (`wo` of CA7-CA9, `ro` after a reversal, RV1) become `rw`. No new edge, start or demand row. | at most one re-delivery per row (`changes_le_one`) | B2 |

#### Spec §8.5 DV3 (round 39 form)

| DV3 | Memory: one kind field per `[any]` leaf, both directions | bytes, not counts | — |

#### Spec M11 (round 39 form)

| M11 | the pair kind and the lift are claims at the relation level (`Kind.Holds` on one instance and one region); `insertLift` has an abstract cover relation | DC7 (a multi-premise row, M1) and LJ4 (a cover across premises) are not modeled (B17, B20) |

#### Spec §11 store row (round 39 form)

| store | `insert_forget`, `insert_count`, `proto_store_grows`, `proto_store_order_dependent` |

#### Spec §11 cover lift row (round 39 form)

| cover lift (§6) | `liftBelow_sound`, `liftBelow_ro_vector`, `cover_join_sound`, `insertLift_forget`, `insertLift_count` |

#### Spec B2 (round 39 form)

| B2 | DV1 volume (also `wo → rw` and the cover lift) | count re-deliveries per run, split by cause (proto branch only) |

#### Spec B8 (round 39 form)

| B8 | Kind payload in access trees (`FlowTree` leaves, records, prepared programs); `Results.flow` merges nodes under `FlowKey(layer, excl, marks, tail)` (`ApOut.kt:29`), so the kind must stay out of `FlowKey` and join at the merge | an implementation proposal: a side map per row keyed by the leaf path, outside the tree equality |

#### Spec B16 (round 39 form)

| B16 | The cover-lift decay: how many `ro` rows become `rw` by LF2, LF4 and LF9, and how many key-rule firings this removes | proto branch: count lift changes by LF row |

#### Spec B17 (round 39 form)

| B17 | LJ4: `removeFlowCovered` lifts a TAINT derivation into the FLOW row of the same locations; this assumes the TAINT flow is also a FLOW flow (a mark rule can make a TAINT flow alone); which stores call `replaceCovered` | read the `FlowBackedSummaries` callers; if a TAINT-only flow exists, LJ4 gives `rw` |

#### Spec header VERIFIED changes (round 39 form)

round 37 by X7 (the Notation row "companion": CP1, §4.3.1); round 39 by Y1 (K.2: MD6, DS12) and Y3 (§2: the read,
RX1, RX2; its citations in §2.1).

#### Spec header Lean counts (round 39 form)

(namespace `ApSpec.AnyKinds`, on top of `ApSpec.RoAny`; 151 theorems)

#### Spec header example counts (round 39 form)

example checks `ApSpec.AnyKindsOpsExamples` (153 theorems, §11.1)

#### Spec In short, store (round 39 form)

(CP1, §4.3.1), and a FLOW `$` entry meets no `[any]` added fact in a run (INV-F$, §4.6). Open: the engine issue G1
(§10).

#### Spec ES-S4 (round 39 form)

| ES-S4 | a flow below `x` that is not moved belongs to another leaf | a write below makes a separate leaf (`ret.q.[…]` or `ret.q.*`) and makes the covering leaf `rw` (TR7, the cover lift §6); the separate leaf has its own pair (D) or is an N row (HS1 hands off no N row) | INFERENCE |

#### Spec not-ro row (round 39 form)

| TR7, BR6 (writes); CT3, CT10 (cuts); CA2, CA5, CA6, CA10, CA12; DC7; the cover lift (§6); HN1, HN3 | — | not `ro`: `rw` | — |

#### Spec E2-S1 (part) (round 39 form)

and a separate leaf below makes the covering leaf `rw` (the cover lift, §6). So every flow below the entry is the flow of the root extended by the location (`dollar_serves_moved`), and a start below the entry is needed only for a written value, which `ro` excludes |

### 10.19 Text moved out of the spec (round 41, 7 Dec 2026)

Blurb: round 41 changed LF9 (the join keeps the joined kind when a derivation excludes a mark) and added DM1 (in the D
layer a TAINT must row drops the `[any]` rows strictly below it). The blocks below are the spec text before round 41,
word for word.

§6 blurb:

Blurb: the kind is part of the fact (round 40). At an equal position the kinds join into one row (Q-A); a join that
changes the kind gives a new fact, which is delivered (DV1). A row of another position is dropped only under an `rw` row
(the CURRENT `[any]`) or, as CURRENT, under a row without a kind; an `ro` or `wo` row drops no other row, and both rows
stay (Q-B, DV-K). The same law in F and B.

§6 law:

```
insertNEW(store, row) :=                                                                  -- round 40
  if a stored row has position(row) then
       that row becomes kind(stored) ⊔ kind(row)            -- Q-A: one row; a changed kind is a new fact (DV1)
       if it became rw: it drops the rows that it covers    -- the CURRENT cover of an [any] row
  else if a stored row drops row then row is dropped
  else row :: (store without the rows that row drops)
drops(stored, row) := covers(stored, row) (CURRENT) and kind(stored) ∈ {rw, none}   -- none: STAR, `$`, [any-taint]
forget(insertNEW): the CURRENT rows and the rows that an ro or wo row covers (DV-K); the same facts
```

§6 rows:

| # | Covered row | Position | `lift` | Why | Lean |
| --- | --- | --- | --- | --- | --- |
| LF9 | `x.*/∅ → ret.[ro-any]∖{markA}` D, under `x.*/∅ → ret.[ro-any]` D | at | `rw` | for `markA` the covered derivation has no flow | `empty_conn_rw` |

| # | Dir | Stored row | New row | After: OLD | After: NEW (round 40) | Label, reason |
| --- | --- | --- | --- | --- | --- | --- |
| ST10 | F, B | `x.*/∅ → ret.[ro-any]∖{markA}` D | `x.*/∅ → ret.[ro-any]∖{markB}` D (one root and tail, other mark exclusions) | one row `x.*/∅ → ret.[any]` D: the mark exclusions intersect (`FlowGroup.insert` `Groups.kt:37-49`) | one row `x.*/∅ → ret.[rw-any]` D | CHANGED (an equal position, Q-A; LF9: each derivation loses a mark); DV1 |
| ST11 | F, B | `x.*/∅ → ret.[ro-any]` D | `x.*/∅ → ret.[ro-any]∖{markA}` D (at, more excluded marks) | new row dropped | the stored row becomes `x.*/∅ → ret.[rw-any]` D | CHANGED (an equal position, Q-A; LF9); DV1 |

| # | Site | What covers what | NEW (round 40) |
| --- | --- | --- | --- |
| LJ2 | `FlowGroup.insert` `Groups.kt:37-49` | two FLOW trees with one root and tail and other mark exclusions: one tree with the intersection | an equal position (Q-A): one tree with the intersection; its kind is the join, `rw` where a derivation loses a mark (ST10, ST11) |
| LJ3 | `TaintGroup.canonicalize` `Groups.kt:285`, `subtractSubsumed` `:372` | a TAINT `[any]` leaf covers `$`, `*`, `[any-taint]` and `[any]` leaves at or below | only an `rw` leaf covers (ST9); an `ro` or `wo` tree covers only its own equal leaves and is not compacted (ST9a, ST9b) |

§8.5:

| # | Deviation | Bound | Open |
| --- | --- | --- | --- |
| DV1 | Kind decay (conservative join, Q-A): when a join changes a stored kind, the store holds a new fact (`ro → rw`, `wo → rw`) and delivers it to the callers that applied the row. `ro → rw` (ST2, ST7d, ST10, ST11): there the key rule no longer fires, so they get the D reply; the produced fact of the first delivery stays (sound on its derivation), so such a caller has one fact more than CURRENT. `wo → rw` (ST5, as ST2): the caller kinds made from the row (`wo` of CA7-CA9, `ro` after a reversal, RV1) become `rw`. A cover changes no kind (round 40). No new edge, start or demand row. | at most one change per row (`changes_le_one`); the engine delivers a position at most twice (`deliveries_le_two`) | B2 |

### 10.20 Text moved out of the spec (round 42, 7 Dec 2026)

Blurb: round 42 reverted DM1 of round 41. The blocks below are the round-41 spec text of DM1, word for word.

§6 blurb (the DM1 part): "; in the D layer a TAINT must row drops the `[any]` rows strictly below it (DM1, ST12)."

§6 law (the DM1 lines):

```
drops(stored, row) := covers(stored, row) (CURRENT) and kind(stored) ∈ {rw, none}   -- none: STAR, `$`, [any-taint]
                   or dm1(stored, row)                                                -- round 41
dm1(stored, row) := one premise, layer D, one concrete mark (TAINT),
                    stored = p.[any-taint]/E,  row = p·q.[kind-any] with q ≠ [] and first(q) ∉ E (any kind)
forget(insertNEW): the CURRENT rows and the rows that an ro or wo row covers (DV-K), less the D [any] rows that DM1
                   drops; the same claims
```

§6 paragraph:

DM1 (round 41, user decision on O3 of `spec/subsumption-invariant-proof.md` §R7). A D must fact is a may fact (K.2): the
must row `p.[any-taint](markT)/E` D claims every source of the instance at each location below `p` that `E` admits
(LF8). So it claims every location triple of an `[any](markT)` D row strictly below `p` through an admitted first
accessor, and DM1 drops that row. The must row has no kind, so it drops as the CURRENT rows without a kind do (`drops`),
whatever the kind of the covered row, as an `[rw-any]` row drops the `[ro-any]` rows below it (ST6d). A DM1 for `rw`
rows only depends on the arrival order (Z1): an `[rw-any]` row that the must row dropped cannot join a later `[ro-any]`
row at its own path (`dm1_rw_only_order_vector`). K.4 ("only an `rw` row drops a row of another position") reads the
rows with a kind; a row without a kind drops as CURRENT (`drops`), and DM1 adds pairs to that case, so K.4 holds. DM1 is
the D layer only: in the N layer the rule can lose a source/sink pair (user). At the same path DM1 does not act: LJ3 lets `p.[rw-any](markT)` D cover the must row (CURRENT).
A B run has no must row (K13, EX5), so DM1 acts in F runs and in run 1. What DM1 removes: the call results where a
caller fact gives a D must result and another caller fact (or the call cut) gives an `[any]` D result below it (C10 of
`spec/subsumption-invariant-violations.md`; proof §R9).

§6 rows:

| # | Dir | Stored row | New row | After: OLD | After: NEW (round 41) | Label, reason |
| --- | --- | --- | --- | --- | --- | --- |
| ST12 | F, run 1 | `x.*(markT)/∅ → ret.[any-taint](markT)/∅` D | `x.*(markT)/∅ → ret.f.[rw-any](markT)` D; `x.*(markT)/∅ → ret.f.[ro-any](markT)` D; `x.*(markT)/∅ → ret.f.[wo-any](markT)` D (below); the same rows first, then the must row | two rows | one row: the must row | CHANGED (round 41, DM1) (`st12`) |
| ST12a | F, run 1 | `x.*(markT)/∅ → ret.[any-taint](markT)/{f}` D | `x.*(markT)/∅ → ret.f.[rw-any](markT)` D (`f` excluded) | two rows | two rows | CURRENT (`st12`) |
| ST12b | F, run 1 | `x.*(markT)/∅ → ret.[any-taint](markT)/∅` N | `x.*(markT)/∅ → ret.f.[rw-any](markT)` (N layer) | two rows | two rows: DM1 is the D layer only (user) | CURRENT (`st12`) |
| ST12c | F, run 1 | `x.*(markT)/∅ → ret.[any-taint](markT)/∅` D | `x.*(markT)/∅ → ret.[rw-any](markT)` D; `x.*(markT)/∅ → ret.[ro-any](markT)` D (at) | `[rw-any]`: one row, the `[rw-any]` row (LJ3) | `[rw-any]`: the same; `[ro-any]`: two rows | CURRENT (`st12`) |
| ST12d | F, run 1 | `x.*(markT)/∅ → ret.[any-taint](markT)/∅` D | `x.*(markT)/∅ → ret.f.[rw-any](markS)` D (another mark) | two rows | two rows | CURRENT (`st12`) |

LJ3, the round-41 note: "Round 41 (DM1): in the D layer a must leaf covers the `[any]` leaves strictly below it through an admitted accessor, of every kind (ST12)".

§10.2 (the open question of round 41):

#### G2. The form of DM1: every kind (spec) or `[rw-any]` only (round 41)

The user decision on O3 of `spec/subsumption-invariant-proof.md` §R7 asks for a D-layer rule: a must row covers the rows
below it. O3 named `[rw-any]` rows. The spec drops the `[any]` rows of every kind below (DM1, §6), because the `rw`-only
form gives a store that depends on the arrival order.

```java
// premise p.$(markT) (a TAINT start); the rows of one D lane of p at a call r = m(a):
//   a.[any-taint](markT)/∅  D        (a D must fact, MD1-MD8)
//   a.f.[ro-any](markT)      D
//   a.f.[rw-any](markT)      D
Obj m(Obj x) { return x.f; }
```

| Option | Store of the three rows | Results at `r = m(a)` of the must row and `a.f.[ro-any]` | Census (proof §R9) |
| --- | --- | --- | --- |
| A, every kind (spec) | one row `a.[any-taint](markT)/∅` D in every order (`insertNew_order_taint_must`) | `r.[any-taint](markT)/∅` D; an order that applies `a.f.[ro-any]` before the must row arrives also gives `r.[ro-any](markT)` D | no LOSS; I F 222,884 EQUAL of 235,040; I run 1 27,200 of 27,456 |
| B, `[rw-any]` only | `a.f.[ro-any]`, `a.f.[rw-any]`, must: one row (the join `rw` is dropped); must, `a.f.[rw-any]`, `a.f.[ro-any]`: two rows, `a.f.[ro-any]` stays (`dm1_rw_only_order_vector`) | `r.[any-taint](markT)/∅` D and, in the orders that keep it, `r.[ro-any](markT)` D | no LOSS; I F 224,300 EQUAL; I run 1 27,076; the store order is not counted |

Preferred: A. The round-40 law keeps the store independent of the order (Z1, `insertNew_order_*`), and A keeps it so;
the `ro` claim that A drops is a kind claim, never a triple (a delay, as K1 of the proof). B keeps 1,416 + 36 more
census sites EQUAL. The user confirms A or names B.

### 10.21 Text moved out of the spec (round 43, 7 Dec 2026)

Blurb: round 43 rewrote LJ11 as the diagonal half of LJ4. The row below is the round-40 spec text, word for word.

| # | Site | What covers what | NEW (round 40) |
| --- | --- | --- | --- |
| LJ11 | `DiagonalRelations.subtract` `DiagonalRelations.kt:285-292` | a relation leaf covers leaves at or below it (`subtractCovered`; STAR: equal leaves only) | an `ro` or `wo` relation takes the equal-leaf form (`subtractExact`); `rw` as CURRENT |

### 10.22 A concrete STAR entry owns its region (round 44, 23 Dec 2026)

Blurb: RT1 (§4.7) answers question B23(2). CURRENT gave a concrete STAR entry `x.p.*(markT)` the start `x.p.$(markT)`
at or above `x.p`, and no start below it. The law C2K justified this by object identity: the FLOW row of the same entry
carries the fields. The FLOW row can exclude `markT` (an exact cleaner, or the generated reset of a rule that assigns
the mark). Then the law is false, and the engine lost a true flow.

| Option | Starts | Result |
| --- | --- | --- |
| Star (experiment, 23 Dec) | exact facts below the entry only | does not find `stored`: the MAY fact at the entry still gives `$` |
| Wide (experiment, 23 Dec) | also STAR for a MAY fact, at each STAR and `[ro-any]` entry | finds all flows; two acyclic tests with an `[any-taint]` source do not converge |
| Repair of 17 Nov (disjoint cleaner) | FLOW side: keep more fields in the FLOW row | does not find `scrubbed`, `stored` |
| Full position (first form of RT1) | the part of the added fact inside the entry, at the added position | finds all flows of the generated programs; the starts are not bounded in a loop: a rule test (`UnsafeFileUploadServlet#doPost`) had 113 starts in B4 and 1,717 in B6 (CURRENT: 5 and 4) and did not end F9 |
| RT1 only where no saved FLOW row carries the mark | as RT1, behind a check of the saved rows | finds all flows; OWASP Benchmark does not converge without the HZ1 change, as RT1; the check adds a state read for nothing |
| RT1, but `$` for a MAY fact at or above the entry | as RT1 below the entry | loses flows in 38 of 697 generated programs; OWASP Benchmark does not converge without the HZ1 change |
| **RT1** | the starts of an `[any]` entry, inside the entry exclusion; below the entry the first field only | finds all flows of the generated programs, and more of them by F11; the rule test ends; with the HZ1 change for protected rows, the acyclic tests and OWASP Benchmark converge |

Text replaced in the spec: the exception ":43 a STAR entry gives a start below it in run 2 only" now names a FLOW STAR
entry; question B23 (2) is closed.
