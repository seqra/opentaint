# Subsumption invariant: violation report

Status: VIOLATIONS FOUND (round 1, 6 Dec 2026); CLASSIFIED (round 2, 7 Dec 2026): no witness loses a finding. Spec
round 41 (7 Dec: LF9 keeps the join) makes K9 EQUAL; its DM1 (C10 EQUAL) is reverted in round 42 (proof §R9). Branch
`saloed/bidirectional`. No engine change. No spec rule change. The guide (the task and the procedure of a proof round): `spec/subsumption-invariant.md`. The proof,
the model and the counts: `spec/subsumption-invariant-proof.md` (round 1: §1-§8; round 2: §R1-§R8). Lean:
`spec/lean/ApSpec/SubsumptionInvariant.lean`, §7 (round 1: one `decide +kernel` theorem per witness), and
`spec/lean/ApSpec/SubsumptionDelay.lean`, §8 (round 2: the witnesses at a call site); axioms: `propext` only.

The invariant: if `A` subsumes `B`, then `f(A)` subsumes `f(B)`. Each section below gives one root cause: the two
`Origin` edges `A` and `B`, the `F` edge, the sets `X'` and `Y'` of the scheme, the final sets of the two arrival
orders, the count of the class, the theorem, and Java code that makes the three edges by the rows of
`spec/any-kinds.md`. The code is INFERENCE: it follows the spec rows that the comments name; it was not run on the
engine.

Round 2 (the user review of 7 Dec) puts each witness at a call site: the callee code of the snippet, the starts that
the caller facts emit, the rows of these starts, and three result sets `X'`, `X⁺'`, `Y'` (proof §R2). Its verdict is
EQUAL, JOIN-ONLY, DELAY-KIND, DELAY-COARSE or LOSS (proof §R3). No witness is LOSS, and T5 `no_loss` with the checks
of proof §R6.2 shows that no arrival order loses a finding in the bounded model. Each section ends with its round-2
verdict. Round 1 read the `ro` (`wo`) of K1-K5 as refuted by the dropped derivation; that reading is wrong (proof §R1,
E1) and is marked CORRECTED in those sections.

## Notation

The Notation of `spec/any-kinds.md` and of `spec/subsumption-invariant-proof.md` applies. Also:

| Name | Meaning |
| --- | --- |
| `A first`, `B first` | the final set when `A` (or `B`) arrives first at the store of `Origin`; the store drops a dominated edge and re-delivers a dominating or joined edge; the results of a dropped edge stay (proof §5.2) |
| `ret` | the result of the callee in the model. In the code, the caller variable that gets the result (`r`) |
| `h` | the model field `fH` (a field of a summary conclusion) |
| `src()` | a source: `// rule: AssignMark(markT, result.<any>)`; from ZERO it gives `s.[any-taint](markT)/∅` N (DS9, SR1) |
| `pass(a)` | `// rule: CopyAllMarks(arg(0) → result.<any>)`: an `[rw-any]` result (TR10, CA10) |
| `id(a)` | `return a;`, read through its TAINT STAR start (D, DS1): a must caller fact gives a must D result (CA14, MD8) |
| `cm(a)` | `// rule: CopyMark(markT, arg(0) → result)`: a `$` result with the concrete mark (TR15) |
| `T`, `markT` | the concrete mark of the model (`mT`); `∖[3]` is the mark exclusion `∖{markA}` |
| class | the explorer class: origin, direction, rule, cause, reach, order (proof, Notation). Its word LOSS names an edge of `X'` that no edge of `Y'` subsumes, not a finding loss (proof §R1, E2) |
| Round 2 | the verdict at a call site (proof §R3): NEW round 40; in brackets when another rule set differs (LF9 keep-ro, no `xl`, CURRENT) |

Counts: realistic universe, `F / B / run 1`, MEASURED (`results/classes.tsv`). `—`: the class does not occur in that
run.

Common code:

```java
class Obj { Obj f, g, h; }
```

## Summary

| ID | Rule (store) | What breaks | Origin | Order | Realistic count F / B / run 1 | Theorem | Round 2 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| K1 | STAR cover (path edges) | the call kind CA1 vs CA2 | NEW | changes | 2,212 / 2,212 / 1,876 | `k1_star_cover_kind` | DELAY-KIND (CURRENT EQUAL) |
| K2 | LJ2 join (path edges) | the call kind | NEW | changes | 608 / 608 / 512 | `k2_lj2_kind` | DELAY-KIND |
| K3 | STAR cover (summary rows) | `moveKind` | NEW | changes | 1,144 / 1,144 / 1,090 | `k3_summary_star_cover_kind` | DELAY-KIND |
| K4 | LJ4 (summary rows) | `moveKind` | NEW | changes | 120 / 120 / 810 | `k4_lj4_kind` | DELAY-KIND |
| K5 | STAR cover, LJ2 (path edges) | the cut kind CT1 vs CT2 | NEW | changes | 196 / 196 / 124 | `k5_star_cover_cut` | DELAY-KIND |
| K6 | Q-A join `ro ⊔ wo` (summary rows) | the key rule (DV1) | NEW | changes | 3,136 / — / — | `k6_join_key` | EQUAL |
| K7 | `rw` over `ro`, ST3 (summary rows) | the key rule (DV1) | NEW | changes | 1,296 / — / — | `k7_rw_cover_key` | EQUAL |
| K8 | promotion, LJ2, span (path edges) | the key rule on the join | NEW | no change | 768 / — / — | `k8_promote_key` | EQUAL (no `xl`: DELAY-KIND) |
| K9 | Q-A join, LF9 | the join is `rw` | NEW | no change | 2,180 / 2,180 / 2,020 | `k9_lf9_join` | JOIN-ONLY (LF9 keep-ro: EQUAL); round 41: EQUAL |
| C1 | `[any]` over `[any-taint]`, LJ3 | the read of a must premise | PRE | changes | 2,268 / 2,268 / 3,024 | `c1_any_over_must_read` | EQUAL |
| C2 | promotion, LJ2, span | the read of a must premise | PRE | no change | 13,824 / 13,824 / 14,140 | `c2_promote_read` | EQUAL |
| C3 | must cover | the call cut | PRE | changes | 792 / 792 / 1,792 | `c3_must_cover_cut` | DELAY-COARSE |
| C4 | promotion | the call cut | PRE | changes | 80 / 80 / 200 | `c4_promote_cut` | DELAY-KIND |
| C5 | SA (`xl`) | a D row: no D rule | PRE | changes | 1,362 / 1,362 / 5,618 | `c5_sa_demote` | EQUAL |
| C6 | SA (`xl`) | the `[any]` shape | PRE | changes | 768 / 768 / — | `c6_sa_shape` | DELAY-COARSE |
| C7 | SA (`xl`) | the call cut | PRE | changes | 104 / 104 / 288 | `c7_sa_cut` | DELAY-COARSE |
| C8 | must cover, run 1 | the run-1 cover: an N result in one order only | PRE | changes | — / — / 9,404 | `c8_run1_cover_layer` | EQUAL |
| C9 | promotion, run 1 | as C8 | PRE | changes | — / — / 660 | `c9_run1_promote_layer` | does not occur (G1) |
| C10 | must cover, run 1 | the run-1 cover and the call cut | PRE | changes | — / — / 4,340 | `c10_run1_cover_shape` | DELAY-KIND (the DM1 of round 41 made it EQUAL; reverted in round 42) |
| C11 | LJ2 of rows, run 1 | the run-1 cover vs the join | PRE | no change | — / — / 17,600 | `c11_run1_lj2_layer` | EQUAL |
| M1 | `xl` outside SA | model only (not reached) | — | — | 43,554 / 43,554 / 174,402 | `m1_xl_flow` | EQUAL |

The round-1 counts are per triple `(A, B, F)` of the literal scheme. The round-1 B counts include must edges, and the
run-1 counts include edges with field exclusions; a B run and run 1 do not have them (proof §R1, G1, G3). Round 2 does
not recount these classes; its census is per call site (proof §R6.3).

How the counts group the explorer classes (realistic universe):

* K2 = `lj2 kind order` + `span kind order` (caller). K3 = `cover kind order` + `cover cut order` (summary). K5 =
  `cover cut order` + `lj2 cut order` (caller, NEW). K9 = `joinPos kind scheme-only` (caller + summary).
* The NEW `lj2`/`span` `kind`/`cut` classes that are `scheme-only` (caller 1,176 / 1,176 / 864; summary 500 / 500 /
  440) are K2, K3 and K5 with an `F` edge that reads the joined leaf only: both orders deliver the join (proof §5.2).
  The NEW `joinPos key scheme-only` class (summary, F: 320) is K6 in the same form.
* C2 = all PRE GAIN classes of the joins on the caller side with the cause `read`, `shape` or `cut`. C8 = `cover layer
  order` (caller 1,744 + summary 7,660). C10 = `cover shape order` + `promote shape order` + `promote shape both`
  (run 1). C11 = all PRE GAIN classes with the cause `layer` (run 1, both sides) + the summary-side PRE GAIN `shape`
  class of run 1. M1 = all `model` classes.
* With these groups, each reached class of `results/classes.tsv` (realistic universe) is in one ID. The sums agree
  with the totals of proof §5.3.

## Part A. NEW causes (the kinds)

### K1. The STAR cover hides the exclusion that the call reads

Blurb: a STAR fact covers a STAR fact with a larger exclusion (round 40: a leaf without a kind covers). At a call, the
cover gives `ro` (CA1) and the covered fact gives `rw` (CA2).

| | |
| --- | --- |
| A | `p.*/∅ → x.*/∅` N |
| B | `p.*/∅ → x.*/{f}` N |
| F | `x.*/∅ → ret.[ro-any]` D |
| X', B first | `ret.[rw-any]` D |
| Y', A first | `ret.[ro-any]` D |
| Class | NEW LOSS cover kind reached order |

```java
static Obj w(Obj x) {             // start x.*/∅ N
  return x.f;                     // TR1: row x.*/∅ → ret.[ro-any] D                              (F)
}
static Obj m(Obj p, Obj z, boolean c) {   // start p.*/∅ N (restricted F run, DS2)
  Obj x = p;                      // TR8: x.*/∅ N                                                 (A)
  if (c) x.f = z;                 // TR9: x.*/{f} N on this branch                                (B)
  Obj r = w(x);                   // the path-edge store: A covers B (FlowGroup.subtractSubsumed)
  return r;                       // A: r.[ro-any] (CA1); B: r.[rw-any] (CA2, {f} ⊄ ∅)
}
```

Why: the kind of a call result depends on the exclusion of the caller fact (CA1, CA2). The STAR cover drops the fact
with the larger exclusion. On the branch `c`, `w` returns `z`, so no location of `r` comes from `p`. The order `A first`
keeps `r.[ro-any]`; the order `B first` joins both derivations and gives `rw`. The spec uses a similar argument for
summary rows: Z2 and ST9b (round 40) keep both rows, because "the STAR row can hold a `/{g}` derivation". K1 is the
same fact at a call site.

CORRECTED (round 2): round 1 said here that the branch `c` refutes `ro` and that the order `A first` loses that
refutation. That is wrong. K.1 reads `conn` as the may union of the derivations of the run. On the derivation through
`A`, every location of `r` comes from `p.f`, so `ro` holds on that derivation, and so on every union with it (T1
`holds_mono`). The branch `c` adds a derivation; it refutes nothing. The same holds for Z2 (proof §R7, O5).

Round 2 (call site, `k1_k5_delay`): DELAY-KIND. `A` and `B` emit the same start `x.*/∅` N; the callee gives it the
row `F`. The order `A first` gives `r.[ro-any]` D, the order `B first` `r.[rw-any]` D. Both claim every location of
`r`. No loss; the `rw` of one order delays termination (the user reading of 7 Dec). CURRENT: EQUAL (no kinds).

### K2. The LJ2 join gives an instance that the row premise contains

Blurb: LJ2 joins two STAR facts with other exclusions into one fact with the intersection. The join is inside the row
premise; one part is not.

| | |
| --- | --- |
| A | `p.*/∅ → x.*/{f}` N |
| B | `p.*/∅ → x.*/{g}` N |
| F | `x.*/{f} → ret.[ro-any]` D |
| `reduce{A, B}` | `p.*/∅ → x.*/∅` N (LJ2) |
| X', B first | `ret.[rw-any]` D |
| Y', A first | `ret.[ro-any]` D |
| Class | NEW LOSS lj2 kind reached order |

```java
static Obj w(Obj x) {             // start x.*/{f} N (the fact A made it at this call)
  return x.g;                     // TR1, g ∉ {f}: row x.*/{f} → ret.[ro-any] D                    (F)
}
static Obj m(Obj p, Obj z, boolean c) {   // start p.*/∅ N
  Obj x = p;
  if (c) x.f = z;                 // TR9: x.*/{f} N                                               (A)
  else   x.g = z;                 // TR9: x.*/{g} N                                               (B)
  return w(x);                    // FlowGroup.insert joins A and B into J = x.*/∅ N
}                                 // A: r.[ro-any] (CA1); B: r.[rw-any] (CA2, {g} ⊄ {f}); J: r.[ro-any]
```

Why: as K1. On the `else` branch `w` returns `z`. `A first` delivers `A` and `J`: both read `ro`. `B first` delivers
`B` and `J`: `rw ⊔ ro = rw`. A TAINT form uses the span join (`span kind order`).

Round 2 (`k1_k5_delay`): DELAY-KIND, as K1.

### K3. The STAR cover of summary rows hides the write that `moveKind` reads

Blurb: the summary-side form of K1. Two callee rows with a STAR target; the covered row has an exclusion, so an `ro`
caller fact moves with `rw`.

| | |
| --- | --- |
| A | `x.*/∅ → ret.*/∅` N |
| B | `x.*/∅ → ret.*/{f}` N |
| F | `p.*/∅ → x.[ro-any]` D |
| X', B first | `ret.[rw-any]` D |
| Y', A first | `ret.[ro-any]` D |
| Class | NEW LOSS cover kind reached order |

```java
static Obj w(Obj x, Obj z, boolean c) {   // start x.*/∅ N
  if (c) x.f = z;                 // TR9: x.*/{f} N on this branch
  return x;                       // rows A = x.*/∅ → ret.*/∅ N and B = x.*/∅ → ret.*/{f} N
}                                 // the summary store: A covers B (STAR cover)
static Obj m(Obj p, Obj z, boolean c) {   // start p.*/∅ N
  Obj x = p.h;                    // TR1: x.[ro-any] D                                            (F)
  return w(x, z, c);              // A: r.[ro-any] (moveKind keeps the region); B: r.[rw-any] (r.f holds z)
}
```

Why: on the branch `c`, `r.f` holds `z`, which does not come from `p`. The cover removes the row that gives `rw`. With
a field limit, the same cover gives K3 with cut kinds (`cover cut order`, summary side).

Round 2 (`k1_k5_delay`): DELAY-KIND. The two flows of `w` give the rows `A` and `B` for the one start `x.*/∅` N; the
summary store keeps `A`. With `A` only, `F` gives `r.[ro-any]` D, which is sound and precise (T1); the order that
delivers `B` too gives `r.[rw-any]` D. Both claim every location of `r`: a termination delay (the user reading).

### K4. LJ4 hides the TAINT row that `moveKind` reads

Blurb: in a summary store, the row of the FLOW start covers the row of the TAINT STAR start (LJ4). The TAINT row has
the write.

| | |
| --- | --- |
| A | `x.*/∅ → ret.*/∅` N (the FLOW start) |
| B | `x.*(T)/∅ → ret.*(T)/{f}` D (the TAINT STAR start) |
| F | `p.*(T)/∅ → x.[ro-any](T)` D |
| X', B first | `ret.[rw-any](T)` D |
| Y', A first | `ret.[ro-any](T)` D |
| Class | NEW LOSS lj4 kind reached order |

```java
static Obj w(Obj x, Obj z, boolean c) {
  if (c) x.f = z;
  return x;
}
// w has two starts. The FLOW STAR start x.*/∅ N (another call passes a FLOW fact, DS2; NF1 removed only the C2 FLOW
// form) gives A = x.*/∅ → ret.*/∅ N. The TAINT STAR start x.*(T)/∅ D (DS1) gives B = x.*(T)/∅ → ret.*(T)/{f} D.
// removeFlowCovered (LJ4) drops B under A (the STAR leaf at an equal path, ∅ ⊆ ∅ ∪ {f}).
static Obj m(Obj p, Obj z, boolean c) {   // TAINT STAR start p.*(T)/∅ D
  Obj x = p.h;                    // TR3: x.[ro-any](T) D                                         (F)
  return w(x, z, c);              // A: r.[ro-any](T); B: r.[rw-any](T)
}
```

Why: as K3. The FLOW row has no write on its derivation that the TAINT row has: LJ4 compares one leaf with one leaf,
not the derivations.

Round 2 (`k1_k5_delay`): DELAY-KIND, as K3; the FLOW start `x.*/∅` N comes from another caller (LJ4).

### K5. The STAR cover and the call cut

Blurb: the call cut gives `wo` from a STAR fact inside the premise instance (CT1) and `rw` from a fact with a larger
exclusion (CT2).

| | |
| --- | --- |
| A | `p.*/∅ → x.f.g.*/∅` N |
| B | `p.*/∅ → x.f.g.*/{f}` N |
| F | `x.*/∅ → ret.h.*/∅` N |
| X', B first | `ret.h.f.[rw-any]` D |
| Y', A first | `ret.h.f.[wo-any]` D |
| Class | NEW LOSS cover cut reached order (also `lj2 cut`) |

```java
// field limit 2
static Obj w(Obj x) {             // start x.*/∅ N
  Obj t = new Obj();
  t.h = x;
  return t;                       // row x.*/∅ → ret.h.*/∅ N                                       (F)
}
static Obj m(Obj p, Obj z, boolean c) {   // start p.*/∅ N
  Obj x = new Obj();
  x.f = new Obj();
  x.f.g = p;                      // x.f.g.*/∅ N                                                  (A)
  if (c) x.f.g.f = z;             // x.f.g.*/{f} N on this branch                                 (B)
  return w(x);                    // r.h.f.g.* is cut at r.h.f: A gives [wo-any] (CT1), B gives [rw-any] (CT2)
}
```

Why: `wo` claims that every premise location lands below `r.h.f`. On the branch `c`, the start value of `p.f` reaches
nothing. The cover removes that derivation before the cut reads it.

CORRECTED (round 2): as K1. On the derivation through `A`, every premise location lands below `r.h.f`, so `wo` holds on
the union (T1). The branch `c` does not refute it.

Round 2 (`k1_k5_delay`): DELAY-KIND, as K1 with the cut kinds (`wo` vs `rw`, CT1, CT2).

### K6. The key rule reads `ro` before the kind join (DV1)

Blurb: two callee rows at one position, `ro` and `wo`, join to `rw` (Q-A, ST2). The key rule fires for the `ro` row
only. The spec states this case (DV1, SA7).

| | |
| --- | --- |
| A | `x.*/∅ → ret.h.[ro-any]` D |
| B | `x.*/∅ → ret.h.[wo-any]` D |
| F | `p.[any-taint]/∅ → x.[any-taint]/∅` N |
| `reduce{A, B}` | `x.*/∅ → ret.h.[rw-any]` D (Q-A) |
| X', A first | `ret.h.[any-taint]/∅` N (the produced fact) |
| Y', B first | `ret.h.[rw-any]` D |
| Class | NEW LOSS joinPos key reached order |

```java
// field limit 1
static Obj w(Obj x, boolean c) {  // start x.*/∅ N
  Obj t = new Obj();
  if (c) {
    t.h = x.f;                    // TR1, TR6': row x.*/∅ → ret.h.[ro-any] D                      (A)
  } else {
    Obj u = new Obj();
    u.g = x;                      // u.g.*/∅ N
    t.h = u;                      // CT1: t.h.g.* cut to t.h.[wo-any]: row x.*/∅ → ret.h.[wo-any] D  (B)
  }
  return t;                       // the summary store joins A and B: x.*/∅ → ret.h.[rw-any] D (ST2)
}
static Obj m(Obj p, boolean c) {  // must start p.[any-taint]/∅ N (K12)
  Obj x = p;                      // x.[any-taint]/∅ N                                            (F)
  return w(x, c);                 // A first: the key rule (K1 of §2.3): r.h.[any-taint]/∅ N; the join re-delivers
}                                 // r.h.[rw-any] D, and the produced fact stays (DV1). B first: r.h.[rw-any] D only
```

Why: DV1 says: "the produced fact of the first delivery stays (sound on its derivation), so such a caller has one fact
more than CURRENT". The re-delivery of the user rule cannot remove a produced fact. So the final store depends on the
order. On the `else` branch, `r.h` is a new object; only `r.h.g` holds a value of `p`.

Round 2 (call site, `k6_k7_equal`): EQUAL. The caller fact `x.[any-taint]/∅` N emits the must start (K12). The callee
gives it the row `x.[any-taint]/∅ → ret.h.[any-taint]/∅` N (the flow `t.h = x.f`) and the cut row `ret.h.[rw-any]` D.
In every order the result is `r.h.[any-taint]/∅` N: it covers the D replies of the STAR-start rows `A`, `B` and their
join (SB1; HZ1 on the hand-off, SA at a ZERO premise). Without the cross-layer rule it is EQUAL too (each order keeps
the same D leaf). The user reading (SA) agrees.

### K7. The `rw` row over the `ro` row and the key rule (DV1)

Blurb: ST3: a stored `rw` row takes an `ro` row with no delivery. ST2: a stored `ro` row changes to `rw` and is
delivered again.

| | |
| --- | --- |
| A | `x.*/∅ → ret.[rw-any]` D |
| B | `x.*/∅ → ret.[ro-any]` D |
| F | `p.[any-taint]/∅ → x.[any-taint]/∅` N |
| X', B first | `ret.[any-taint]/∅` N |
| Y', A first | `ret.[rw-any]` D |
| Class | NEW LOSS cover key reached order |

```java
static Obj w(Obj x, boolean c) {  // start x.*/∅ N
  if (c) return x.f;              // TR1: row x.*/∅ → ret.[ro-any] D                              (B)
  return pass(x);                 // TR10, CA10: row x.*/∅ → ret.[rw-any] D                       (A)
}
static Obj m(Obj p, boolean c) {  // must start p.[any-taint]/∅ N
  Obj x = p;                      // x.[any-taint]/∅ N                                            (F)
  return w(x, c);                 // B first: r.[any-taint]/∅ N (key rule), then DV1: r.[rw-any] D; both stay
}                                 // A first: ST3, no delivery: r.[rw-any] D only
```

Why: as K6.

Round 2 (`k6_k7_equal`): EQUAL, as K6.

### K8. The promotion makes the key rule fire (no order change)

Blurb: CURRENT joins a must fact with a hole and the must fact of the hole (promotion). The key rule fires for the join
and for neither part.

| | |
| --- | --- |
| A | `p.[any-taint]/∅ → x.[any-taint]/{f}` N |
| B | `p.[any-taint]/∅ → x.f.[any-taint]/∅` N |
| F | `x.*/∅ → ret.[ro-any]` D |
| `reduce{A, B}` | `p.[any-taint]/∅ → x.[any-taint]/∅` N (promotion) |
| X' | `ret.[rw-any]` D |
| Y', A first, B first | `ret.[any-taint]/∅` N |
| Class | NEW GAIN promote key reached scheme-only (also `lj2 key`, `span key`) |

```java
static Obj w(Obj x) {             // start x.*/∅ N
  return x.f;                     // TR1: row x.*/∅ → ret.[ro-any] D                              (F)
}
static Obj m(Obj p) {             // must start p.[any-taint]/∅ N
  Obj x = p;                      // x.[any-taint]/∅ N
  x.f = p.g;                      // keep: x.[any-taint]/{f} N (A); write: x.f.[any-taint]/∅ N (B)
  return w(x);                    // FlowGroup.promotion: J = x.[any-taint]/∅ N
}                                 // A: r.[rw-any] (CA12, K2); B: r.[rw-any] (K5); J: r.[any-taint]/∅ N (K1)
```

Why: `f(J)` is more than `f(A) ⊔ f(B)`. The engine delivers `J` in both orders, so the final store does not change.
The scheme fails because it compares with the parts.

Round 2 (`k8_equal`): EQUAL. The parts emit their own starts (`x.[any-taint]/{f}` N, `x.f.*/∅` N, `x.$` N), the join
emits `x.[any-taint]/∅` N; every order gives `r.[any-taint]/∅` N. Without the cross-layer rule in the result store:
DELAY-KIND (the order with the parts also keeps `r.[rw-any]` D): the termination delay of the user reading.

### K9. The kind join LF9 (no order change)

Blurb: `ro` and `ro∖{markA}` at one position join to `rw` (ST11, LF9). After a row that excludes `markA`, each part
gives `ro∖{markA}`.

| | |
| --- | --- |
| A | `p.*/∅ → x.[ro-any]` D |
| B | `p.*/∅ → x.[ro-any]∖{markA}` D |
| F | `x.*/∅ → ret.*∖{markA}/∅` N |
| `reduce{A, B}` | `p.*/∅ → x.[rw-any]` D (LF9) |
| X' | `ret.[ro-any]∖{markA}` D |
| Y', A first, B first | `ret.[rw-any]∖{markA}` D |
| Class | NEW GAIN joinPos kind reached scheme-only |

```java
static Obj w(Obj x) {             // start x.*/∅ N
  clean(x);                       // rule: RemoveMark(markA, arg(0).<any>): x.*∖{markA}/∅ N (INFERENCE: the FLOW form of CL5)
  return x;                       // row x.*/∅ → ret.*∖{markA}/∅ N                                (F)
}
static Obj m(Obj p, boolean c) {  // start p.*/∅ N
  Obj x = p.f;                    // TR1: x.[ro-any] D                                            (A)
  if (c) clean(x);                // the same rule: x.[ro-any]∖{markA} D                          (B)
  return w(x);                    // the store joins A and B: x.[rw-any] D (ST11)
}
```

Why: LF9 gives `rw` because one derivation has no flow for `markA`. After `F`, no result has a flow for `markA`, so
the reason of LF9 is gone. The join loses `ro`; the parts keep it. Precision only; the final store does not change with
the order.

Round 2 (`k9_lf9`): JOIN-ONLY. Every order delivers the join `x.[rw-any]` D (ST11), so every order gives
`r.[rw-any]∖{A}` D. With LF9 keep-ro (the join keeps `ro`): EQUAL. T2 `lf9_keep_ro` proves that keeping `ro` is sound
per mark: the mark A has only the flow of the derivation `x.[ro-any]`, and that derivation is `ro`. This is the user
reading of 7 Dec. It is a spec change (LF9, ST10, ST11): OPEN (proof §R7, O1).

Round 41 (spec/any-kinds.md: LF9 keeps the join, user decision on O1): EQUAL. The join of `x.[ro-any]` and
`x.[ro-any]∖{markA}` is `x.[ro-any]` (ST10, ST11).

## Part B. PRE causes (CURRENT has them)

### C1. An `[any]` fact covers a must fact; only the must fact reads a must premise

Blurb: LJ3: a TAINT `[any]` leaf covers every leaf at or below it. A must premise of the callee reads a must caller
fact, not an `[any]` fact.

| | |
| --- | --- |
| A | `zero → x.[rw-any](T)` D |
| B | `zero → x.[any-taint](T)/∅` D |
| F | `x.[any-taint]/∅ → ret.*/∅` N |
| X', B first | `ret.[any-taint](T)/∅` D |
| Y', A first | none |
| Class | PRE LOSS cover read reached order |

```java
static Obj w(Obj x) {             // must start x.[any-taint]/∅ N (another call passes a must fact, K12)
  return x;                       // row x.[any-taint]/∅ → ret.*/∅ N                               (F)
}
static Obj m(boolean c) {         // ZERO start
  Obj s = src();                  // s.[any-taint](T)/∅ N
  Obj x;
  if (c) x = pass(s);             // TR10: x.[rw-any](T) D                                        (A)
  else   x = id(s);               // CA14, MD8: x.[any-taint](T)/∅ D                              (B)
  return w(x);                    // LJ3: A covers B. B reads the must premise of w; A does not
}
```

Why: the cover is a claim about locations; the read of a premise is a claim about the shape of the fact. `A` reads
other premises of `w` (a STAR start), so this result goes, and coarser results replace it.

Round 2 (call site, `c1_c2_equal`): EQUAL. `A` emits its own STAR starts and gets `r.[rw-any](T)` D from their rows; that
result covers what `B` reads from the must premise. The user reading: a must start comes only from a delivered must
fact (the emission), so a dropped must fact emits nothing and needs nothing.

### C2. A join makes a must fact that a must premise reads (no order change)

Blurb: as K8, with a must premise: the parts do not read it, the join does.

| | |
| --- | --- |
| A | `p.[any-taint]/∅ → x.[any-taint]/{f}` N |
| B | `p.[any-taint]/∅ → x.f.[any-taint]/∅` N |
| F | `x.[any-taint]/∅ → ret.*/∅` N |
| X' | none |
| Y', A first, B first | `ret.[any-taint]/∅` N |
| Class | PRE GAIN promote read reached scheme-only (also `lj2`, `span`; `read`, `shape`, `cut`) |

```java
static Obj w(Obj x) {             // must start x.[any-taint]/∅ N
  return x;                       // row x.[any-taint]/∅ → ret.*/∅ N (K12)                         (F)
}
static Obj m(Obj p) {             // must start p.[any-taint]/∅ N
  Obj x = p;
  x.f = p.g;                      // A = x.[any-taint]/{f} N, B = x.f.[any-taint]/∅ N; promotion: x.[any-taint]/∅ N
  return w(x);                    // only the join reads the must premise: r.[any-taint]/∅ N
}
```

Round 2 (`c1_c2_equal`): EQUAL. The join emits the must start and reads the must premise. Without the join, the parts
emit their own starts (`x.[any-taint]/{f}` N, `x.f.*/∅` N, `x.$` N), and their rows give the same final result. The user
reading: "merge before the call: the summary applies; no merge: the initial facts are emitted and give new applicable
summary edges".

### C3. The must cover and the call cut

Blurb: a must fact covers a must fact below it. The call cut turns the deeper result into `[rw-any]` D, which has no
exclusion; the must result keeps its exclusion, so it does not cover the cut result.

| | |
| --- | --- |
| A | `zero → x.f.[any-taint](T)/{f}` N |
| B | `zero → x.f.g.[any-taint](T)/∅` N |
| F | `x.*/∅ → ret.h.*/∅` N |
| X', B first | `ret.h.f.[any-taint](T)/{f}` N, `ret.h.f.[rw-any](T)` D |
| Y', A first | `ret.h.f.[any-taint](T)/{f}` N |
| Class | PRE LOSS cover cut reached order |

```java
// field limit 2; w as in K5 (row x.*/∅ → ret.h.*/∅ N)                                           (F)
static Obj m(boolean c) {         // ZERO start
  Obj x = new Obj();
  x.f = src();                    // x.f.[any-taint](T)/∅ N
  x.f.f = null;                   // keep: x.f.[any-taint](T)/{f} N                               (A)
  if (c) x.f.g = src();           // x.f.g.[any-taint](T)/∅ N on this branch                      (B)
  return w(x);                    // A: r.h.f.[any-taint](T)/{f} N; B: r.h.f.g cut to r.h.f.[rw-any](T) D (CT7)
}
```

Why: the cut result claims `r.h.f.f` too, which `A` excludes. The order `B first` has one D fact more.

Round 2 (`c3_c7`): DELAY-COARSE. The order that delivers `B` keeps the cut `r.h.f.[rw-any](T)` D beside
`r.h.f.[any-taint](T)/{f}` N; it claims `r.h.f.f`, which no flow makes. No loss; one order keeps a coarser D leaf: a
termination delay (the user reading).

### C4. The promotion and the call cut

| | |
| --- | --- |
| A | `zero → x.f.[any-taint](T)/{g}` D |
| B | `zero → x.f.g.[any-taint](T)/∅` D |
| F | `x.*/∅ → ret.h.*/∅` N |
| `reduce{A, B}` | `zero → x.f.[any-taint](T)/∅` D (`fillMustHole`) |
| X', B first | `ret.h.f.[rw-any](T)` D |
| Y', A first | `ret.h.f.[any-taint](T)/∅` D |
| Class | PRE LOSS promote cut reached order |

```java
// field limit 2; w as in K5                                                                       (F)
static Obj m() {                  // ZERO start
  Obj s = src();
  Obj x = new Obj();
  x.f = id(s);                    // CA14, MD8: x.f.[any-taint](T)/∅ D
  x.f.g = id(s);                  // keep: x.f.[any-taint](T)/{g} D (A); write: x.f.g.[any-taint](T)/∅ D (B)
  return w(x);                    // A: r.h.f.[any-taint](T)/{g} D; B: cut r.h.f.[rw-any](T) D; join: r.h.f.[any-taint](T)/∅ D
}
```

Why: the cut result of `B` is `[rw-any]` D, which covers the must D result of `A`. `B first` keeps `[rw-any]`; `A first`
keeps the must D fact of the join.

Round 2 (`c3_c7`): DELAY-KIND. The cut `[rw-any]` D leaf and the must D leaf claim the same locations; the D layer
has no must-over-`[any]` cover (proof §R7, O3).

Round 41: DELAY-KIND (no change). Its two D leaves `r.h.f.[rw-any](T)` and `r.h.f.[any-taint](T)/∅` are at one path,
where LJ3 lets the `[rw-any]` leaf cover the must leaf; the DM1 of round 41 acted only strictly below (proof §R9).
They claim the same triples.

### C5. SA and a D row: no D rule relates the results

Blurb: SA drops a D reply under an N result of the same caller leaf (SA1, `RunMethodCallServices.kt:657-677`). The
cross-layer rule lets an N must leaf cover a D `$` leaf at its root. After a D row both results are D, and no D rule
lets a must leaf cover a `$` leaf (LJ3: a TAINT `[any-taint]` leaf never covers a `$` leaf).

| | |
| --- | --- |
| A | `zero → x.[any-taint](T)/∅` N (a saved-record result) |
| B | `zero → x.$(T)` D (a D reply of the same call) |
| F | `x.*(T)/∅ → ret.*(T)/∅` D (`id`, its TAINT STAR start) |
| X', B first | `ret.[any-taint](T)/∅` D, `ret.$(T)` D |
| Y', A first | `ret.[any-taint](T)/∅` D |
| Class | PRE LOSS xl demote reached order |

```java
static Obj k(Obj a, boolean c) {
  if (c) return a;                // a saved TAINT must record a.[any-taint](T)/∅ → ret.[any-taint](T)/∅ N (MD6)
  return cm(a);                   // the TAINT STAR start a.*(T)/∅ D: row a.*(T)/∅ → ret.$(T) D (TR15, DS8)
}                                 // (INFERENCE: a must record on one path, as the rows of §6 are per derivation)
static Obj m(boolean c) {         // ZERO start
  Obj s = src();
  Obj x = k(s, c);                // replies: x.[any-taint](T)/∅ N (A) and x.$(T) D (B); SA drops B under A
  return id(x);                   // A: r.[any-taint](T)/∅ D (CA14); B: r.$(T) D                  (F)
}
```

Why: the D `$` fact is inside the region of the must D fact, so it adds no location. But the D rules do not see this,
so the order `B first` has one D fact more.

Round 2 (`c3_c7`): EQUAL.

### C6. SA and the `[any]` shape

| | |
| --- | --- |
| A | `zero → x.[any-taint](T)/∅` N |
| B | `zero → x.[rw-any](T)` D |
| F | `x.*/∅ → ret.*/{f}` N |
| X', B first | `ret.[any-taint](T)/{f}` N, `ret.[rw-any](T)` D |
| Y', A first | `ret.[any-taint](T)/{f}` N |
| Class | PRE LOSS xl shape reached order |

```java
static Obj k(Obj a, boolean c) {
  if (c) return a;                // saved must record (as C5)                                     → A
  return pass(a);                 // TAINT STAR start: row a.*(T)/∅ → ret.[rw-any](T) D            → B
}
static Obj w(Obj x) {             // start x.*/∅ N
  x.f = null;                     // TR9: x.*/{f} N
  return x;                       // row x.*/∅ → ret.*/{f} N                                       (F)
}
static Obj m(boolean c) {         // ZERO start
  Obj x = k(src(), c);            // SA drops B under A
  return w(x);                    // A: r.[any-taint](T)/{f} N; B: r.[rw-any](T) D (the [any] shape has no exclusion)
}
```

Why: the `[rw-any]` D result claims `r.f` too, which `w` overwrites. So the order `B first` has a D fact that the
derivation through `A` does not support.

Round 2 (`c3_c7`): DELAY-COARSE, as C3: `r.[rw-any](T)` D claims `r.f`, which `w` overwrites.

### C7. SA and the call cut

| | |
| --- | --- |
| A | `zero → x.f.[any-taint](T)/{f}` N |
| B | `zero → x.f.g.$(T)` D |
| F | `x.*/∅ → ret.h.*/∅` N |
| X', B first | `ret.h.f.[any-taint](T)/{f}` N, `ret.h.f.[wo-any](T)` D |
| Y', A first | `ret.h.f.[any-taint](T)/{f}` N |
| Class | PRE LOSS xl cut reached order |

```java
// field limit 2; w as in K5                                                                       (F)
static Obj k(Obj a, boolean c) {
  Obj t = new Obj();
  t.f = a;
  t.f.f = null;                   // saved must record: a.[any-taint](T)/∅ → ret.f.[any-taint](T)/{f} N  → A
  if (!c) t.f.g = cm(a);          // TAINT STAR start: row a.*(T)/∅ → ret.f.g.$(T) D                  → B
  return t;
}
static Obj m(boolean c) {         // ZERO start
  Obj x = k(src(), c);            // SA drops B under A (g ∉ {f})
  return w(x);                    // B: r.h.f.g.$ cut to r.h.f.[wo-any](T) D (CT6); A keeps /{f}
}
```

Why: as C3, for the cross-layer cover.

Round 2 (`c3_c7`): DELAY-COARSE, as C3.

### C8. Run 1: the run-1 cover demotes the result of the cover, not of the covered fact

Blurb: in run 1, a result that meets the exclusion of a row loses the exclusion and becomes D (DS4, `put`
`EdgeApplication.kt:172-174`). The must cover drops a fact whose result does not meet the exclusion and stays N.

| | |
| --- | --- |
| A | `zero → x.[any-taint](T)/∅` N |
| B | `zero → x.f.[any-taint](T)/∅` N |
| F | `x.*/∅ → ret.*/{g}` N |
| X', B first | `ret.[any-taint](T)/∅` D, `ret.f.[any-taint](T)/∅` N |
| Y', A first | `ret.[any-taint](T)/∅` D |
| Class | PRE LOSS cover layer reached order (run 1) |

```java
// run 1
static Obj w(Obj x) {             // policy start x.*/∅ N
  x.g = null;                     // TR9: x.*/{g} N
  return x;                       // row x.*/∅ → ret.*/{g} N                                       (F)
}
static Obj m(boolean c) {         // ZERO start
  Obj x;
  if (c) { x = src(); }           // x.[any-taint](T)/∅ N                                          (A)
  else   { x = new Obj(); x.f = src(); }   // x.f.[any-taint](T)/∅ N                               (B)
  return w(x);                    // A: r.[any-taint](T)/{g} N, the run-1 cover: r.[any-taint](T)/∅ D
}                                 // B: r.f.[any-taint](T)/∅ N (f ≠ g: no exclusion meets it)
```

Why: the order `B first` has the N fact `r.f.[any-taint](T)/∅`; the order `A first` has only D facts. An N fact
confirms a result in run 1; a D fact needs a later run. So the run-1 result at `r.f` depends on the order. The summary
side has the same class (7,660): two rows `x.*/∅ → ret.[any-taint]/{f}` N and `x.*/∅ → ret.h.[any-taint]/∅` N.

Round 2 (call site, `c8_c11_run1`): EQUAL. Run 1 has no exclusions (spec Y2, G1): the run-1 write `x.g = null` gives
the row `x.*/∅ → ret.*/∅` D (TR3a, DS4), not the row `F` of round 1. With that row both facts give D results, and the
orders agree (the user reading).

### C9. Run 1: the promotion (as C8)

| | |
| --- | --- |
| A | `zero → x.[any-taint](T)/{f}` N |
| B | `zero → x.f.[any-taint](T)/∅` N |
| F | `x.*/∅ → ret.*/{g}` N |
| X', B first | `ret.[any-taint](T)/∅` D, `ret.f.[any-taint](T)/∅` N |
| Y', A first | `ret.[any-taint](T)/∅` D |
| Class | PRE LOSS promote layer reached order (run 1) |

```java
// run 1; w as in C8                                                                                (F)
static Obj m() {                  // ZERO start
  Obj x = src();                  // x.[any-taint](T)/∅ N
  x.f = src();                    // keep: x.[any-taint](T)/{f} N (A); write: x.f.[any-taint](T)/∅ N (B); promotion
  return w(x);
}
```

Round 2 (`c8_c11_run1`, `sC9.real = false`): does not occur. `A = x.[any-taint](T)/{f}` has an exclusion, and run 1
has none (G1).

### C10. Run 1: the must cover and the call cut

| | |
| --- | --- |
| A | `zero → x.[any-taint](T)/∅` N |
| B | `zero → x.f.g.[any-taint](T)/∅` N |
| F | `x.*/∅ → ret.h.*/{g}` N |
| X', B first | `ret.h.[any-taint](T)/∅` D, `ret.h.f.[rw-any](T)` D |
| Y', A first | `ret.h.[any-taint](T)/∅` D |
| Class | PRE LOSS cover shape reached order (run 1) |

```java
// run 1, field limit 2
static Obj w(Obj x) {             // policy start x.*/∅ N
  Obj t = new Obj();
  t.h = x;
  t.h.g = null;                   // t.h.*/{g} N
  return t;                       // row x.*/∅ → ret.h.*/{g} N                                     (F)
}
static Obj m(boolean c) {         // ZERO start
  Obj x;
  if (c) { x = src(); }                                   // (A)
  else   { x = new Obj(); x.f = new Obj(); x.f.g = src(); }   // (B)
  return w(x);                    // A: r.h.[any-taint](T)/{g} N, run-1 cover: /∅ D; B: cut r.h.f.[rw-any](T) D
}
```

Why: the run-1 cover makes the result of `A` D; a D must leaf does not cover the cut `[rw-any]` D leaf below it (LJ3
in the D layer has no must-over-`[any]` case).

Round 2 (`c8_c11_run1`): DELAY-KIND. Without exclusions (G1) the row is `x.*/∅ → ret.h.*/∅` D; the results are
`r.h.[any-taint](T)/∅` D and, in the order that delivers `B`, the cut `r.h.f.[rw-any](T)` D. Both claim the same
locations. The delay stays without exclusions, because the D layer has no must-over-`[any]` cover (proof §R7, O3).

Round 41 (DM1, user decision on O3): EQUAL. The D must leaf `r.h.[any-taint](T)/∅` drops the cut leaf
`r.h.f.[rw-any](T)` D below it. Round 42 (user): DM1 reverted ("We already have an SA rule for this purpose. The cases
which are not coverd by SA may lead to source/sink pair lose"): DELAY-KIND again.

### C11. Run 1: the LJ2 join keeps N, the run-1 cover gives D (no order change)

| | |
| --- | --- |
| A | `x.*/∅ → ret.*/{f}` N |
| B | `x.*/∅ → ret.*/{g}` N |
| F | `p.*/∅ → x.*/∅` N |
| `reduce{A, B}` | `x.*/∅ → ret.*/∅` N (LJ2) |
| X' | `ret.*/∅` D |
| Y', A first, B first | `ret.*/∅` N |
| Class | PRE GAIN lj2 layer reached scheme-only (run 1) |

```java
// run 1
static Obj w(Obj x, Obj z, boolean c) {   // policy start x.*/∅ N
  if (c) x.f = z; else x.g = z;   // rows A = x.*/∅ → ret.*/{f} N, B = x.*/∅ → ret.*/{g} N
  return x;                       // FlowGroup.insert: x.*/∅ → ret.*/∅ N
}
static Obj m(Obj p, Obj z, boolean c) {   // start p.*/∅ N
  Obj x = p;                      // x.*/∅ N                                                      (F)
  return w(x, z, c);              // A, B: the run-1 cover drops the exclusion: r.*/∅ D; the join: r.*/∅ N
}
```

Why: two widenings with two layers. The run-1 cover marks a dropped exclusion with D (DS4, K.2: a run-1 D STAR fact
claims nothing). The LJ2 join drops the exclusions and keeps N. Both orders deliver the join.

Round 2 (`c8_c11_run1`): EQUAL. In run 1 the writes give D rows without exclusions, so no join changes the layer.

### M1. The cross-layer rule outside SA (model only)

| | |
| --- | --- |
| A | `p.*/∅ → x.*/∅` N |
| B | `p.*/∅ → x.*/∅` D (run 1) |
| F | `x.*/∅ → ret.[any-taint]/{f}` N |
| X' | `ret.[rw-any]` D |
| Y' | `ret.[any-taint]/∅` D |

The relation has `xl` on caller edges and on summary rows. The engine drops a caller edge by `xl` only as SA (a D
TAINT reply under an N TAINT result at a ZERO caller premise). So the engine does not drop `B` here (a FLOW leaf).
HZ (`crossLayerRemaining` at the hand-off) leaves the summary rows in the store. All `model` classes (43,554 / 43,554
/ 174,402) are `xl` drops of this kind: FLOW leaves, TAINT leaves at a non-ZERO premise, and summary rows. No code is
given: the engine does not reach them.

Round 2 (`c8_c11_run1`): EQUAL. The run-1 write gives a D row without an exclusion, and the result store applies
`xl` only as SA and HZ1 (proof §R1, G4).

## Part C. Fix directions (OPEN)

Blurb: the directions that the violations suggest. Each is a decision for the user. The proof chose none.

Round 2 (proof §R7): no direction is needed for soundness, because no witness loses a finding. FX1 and FX2 would give up
`ro` and `wo` results that T1 shows sound. FX5 and FX6 match the round-2 reading (accept). FX7 and FX8 can only shorten
a termination delay. The round-2 questions O1 (LF9 keeps the joined kind), O2 (the companion `$` row over a field
write) and O3 (a D must leaf over an `[rw-any]` D leaf below it) are in proof §R7.

| ID | Causes | Direction | Cost or risk |
| --- | --- | --- | --- |
| FX1 | K1-K5 | The call kind of a STAR fact reads the Z2 fact: a STAR leaf can hold a derivation with a larger exclusion. CA1, `moveKind`, CT1 give `rw` from a STAR caller fact or a STAR row that the store can widen | loses `ro`/`wo` at every TR1-like call (CA1, CA14b, CT1); R3-4 asks for the maximal sound kind |
| FX2 | K1-K5 | The STAR, `$` and must covers, LJ2, span, promotion and LJ4 keep both leaves when the two leaves give results of different kinds (a kind-aware cover, as round 40 did for `[any]`) | more facts and rows (CURRENT rules change); the check depends on every row that reads the leaf, so it is not local |
| FX3 | K6, K7 | Keep DV1 (the spec decision): the produced fact stays | breaks the arrival-order requirement of the QZ answer (the order must not change the result of a run) |
| FX4 | K6, K7 | The key rule reads a row only when its kind cannot change in the run | needs a "final kind" signal; risk of a report-based stop (rejected before) |
| FX5 | K8, K9, C2, C11 | Accept: the engine delivers the join in both orders; only the literal scheme fails. Or compare the arrival-order sets in the task instead of `X'`, `Y'` | none in the engine |
| FX6 | C1, C3-C7, C10 | Accept as CURRENT: the extra results are D facts inside the region of a kept fact (C5), coarser D facts (C3, C4, C6, C7, C10), or results of other premises (C1) | order-dependent D facts and demand; no N fact changes |
| FX7 | C1, C3-C7, C10 | Close the rules under the application: D-layer must-over-`$` (C5) and must-over-cut-`[any]` cases; keep a must fact under an `[any]` fact at a call (C1) | new cover cases need their own soundness proof |
| FX8 | C8, C9 | The run-1 cover and the must cover agree: a covered leaf whose result stays N is not dropped in run 1, or the run-1 cover also demotes the results of covered leaves | run-1 confirmed results change with the order now (CURRENT) |
