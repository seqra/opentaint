# R1: PJ then demand keeping (KEEP)

Status: PROPOSAL, 11 Dec 2026. User selects B4 as the boundary and
permits exact family refinement when necessary. No WI.
[Design guide](../../spec/design-guide.md), [proof guide](../../spec/proof-guide.md).
Reference: native PJ/PR/K8 (`06eb17e86`). [Idea II](../../demand-idea.md).

## 1. Policy

```
policy(r) = PJ    if 1 ≤ r ≤ 3
          = KEEP  if r ≥ 4
```

| Operation | Runs 1–3 | Runs ≥4 |
| --- | --- | --- |
| PJ/PR | Native (F1 unrestricted) | None |
| Previous demand | Drop at native handoff | Keep exact D and lineage |
| Ordinary C2 | Native | Native cells; exact family queries |
| Opposite D read | None | Authorized KEEP read |
| Unresolved broad service | PJ | One exact family refinement request |
| N, targets, marks, field cuts | Native | Unchanged |

No added analysis work in runs 1–3. Charge F3 selected-root capture
to the B4 transition. Install selected compact I4 authority at the
handoff/lease; release the replaced scalar owner, retain native
residual owners and exact queries. Earlier EFS tests preserve logical PJ service;
they are component evidence, not validation of KEEP. No PJ or EA1
fallback. A diagnostic capability reject is a failed gate, not an
empty service or production stop.

## 2. State and exact lineage

`r`: run; `dir(r)`: F for odd r, B for even r; `L(r)`: native cut;
`m`: owner, scope and ports.

| Symbol | Definition |
| --- | --- |
| `S_r`, `D_r` | Current admitted service, its D rows |
| `N_<r` | Native saved NORMAL authority |
| `H_r` | Native handoff selection of service, seeds, targets and control |
| `I_r` | Current typed paired C2/C5 permissions |
| `K_r` | Frozen retained D, exact refinement lineage and call dependencies |
| `Q_r` | Live requests from current permissions or retained opposite D |

```
I_(r+1) = H_r.demand; K_(r+1) = ∅                   for r < 3
I_4 = H_3.demand; K_4 = selectedDOrigins(H_3)
S_r = actual service ∪ authorized virtual D service  for r ≥ 4
I_(r+1) = H_r.demand
K_(r+1) = retain(K_r) ∪ selectedDLineage(S_r,H_r)
```

Preservation contract at the start of a run (`requiredHistory`: demand
from completed runs):

```
requiredHistory_r ⊆ decode(K_r) ∪ irrevocablyCovered_r
∀ q∈Live_r : requiredService(q) is supplied or remains pending
```

`irrevocablyCovered` needs an exact normal-cover/no-route receipt
valid for every admissible future stamp and cut. Inactive rows are
not covered rows.

`selectedDOrigins` and `selectedDLineage` refer to true selected D.
`I_r` includes all native typed permissions. Keep exact D endpoints,
accessor identities, owner/ports, producer, raw payload and projection.
Retain enough exact typed support to reconstruct the authorized fiber.
Compute PD5 from all projected origins, including removed origins.
Auxiliary N/control/removed-origin support gives no D read authority.
Apply native selection to virtual service. A certified virtual D has
its own producer run and a parent reference. It is not the old row
with a new date.

Let `J_r = H_r.demand`. A physical split can represent `J_r` with
current indexes and retained factor roots. All native queries and
the logical stop test still see `J_r`.

A semantic split is a separate candidate:

```
P_r ⊆ selectedD(H_r)                    # certified retention only
I_(r+1) = typedView(J_r − P_r, PD5(H_r))
K_(r+1) = retain(K_r) ∪ selectedDLineage(S_r,H_r)
P_r = ∅                                # without a certificate
```

Do not split incomplete provider support or drop control/seed
service. The split needs complete native selection, current service,
later rooted activation and end certificates. Actual D from a
necessary family operation needs no virtual issuance. In g4 the
virtual B4 local F5 diagnostic passes, but immediate B4 Direct fails
native order. Actual selected B4 D from a necessary ranked family
witness passes the exact F5 local native oracle. The result matches
the native report and end, not the uncertified early end. No generic
split selected.

Use shared immutable roots of exact paired paths. Share equal graph
nodes, not distinct producer/lineage identities. Index by owner, ports
and direction. Do not widen independent endpoints, enumerate or
determinize a relation only to retain it.

For an actual refinement keep a receipt of the exact selected parent
region, raw output relation, actual C5 admission/cut, cover and selected
child. Capture roots and operation factors at the original transfer
and handoff. Do not repeat C5 to retain them. A direct renewal has the
exact normalized reversal map. Do not infer ancestry from path geometry.
At the barrier retain only reachable selected-support and required PD5
factors. Release unrelated receipt nodes. A full native event log is
a diagnostic, not the retained representation.

A revocable receipt suppresses work, not retained D. If its stamp
changes, recover the exact parent from retained factors before selection.
Such factors count in `decode(K_r)`. Retention grants no active
permission. Never add the whole `K_r` to `I_r` (RF0: a stale
shallow selector cuts a valid deeper output).

## 3. Late permission and selection

`above(e,c)`: the native PJ geometry and guards
([§2.1](../../spec/summary-application.md)), with no start emission.
`ordinary(e,c)`: native non-PJ cell.

```
C2_KEEP(e,c) = ∅              if above(e,c)
             = ordinary(e,c) otherwise
PR_KEEP = ∅
```

Apply at calls and block boundaries. Late STAR ordinary search uses
prefixes and equality only. A separate request search handles strict
descendants as an exact relation root, not a list of field starts.
An empty relation adds no request. MAY/MUST and native C5 keep their
other cells. P2-CURRENT remains a separate cause of R1: ordinary
transparent service can grow with PJ off. Lift its exact native C2,
C5, CURRENT and handoff relations inside a family. Do not make scalar
keys or rows for each field just to preserve this service. Actual
independent ordinary owners stay native.

`q=(r,m,caller,c,E,σ)`: an actual live caller, its fact, the selected
permission family and current environment (C5/PD5, layers, cuts,
records, targets and dependencies).

For a lineage node `v`, let `match(q,v)` be its compatible region
and `support(v,u)` the recorded parent support of child `u`.

```
residual(q,v) = match(q,v) − ⋃ {support(v,u) | completeCover(q,v,u)}
E(q) = maximal compatible child regions ∪ residual regions
I(q) = nativeScope(I_r,q) ∪ authorizedDormantFiber(K_r,q)
C5(q) = all native compatible pairs of I(q), with their exit budgets
```

For a detached immediate-handoff region `P = P_(r−1)`, use the
original complete typed selection `J = J_(r−1)`. For each actual
origin `o` and raw or NZ1 key `k`, let `F_X(o,k)` be the ordered
compatible C5 fiber of X:

```
F_(I_r)(o,k) ⊕_J F_P(o,k) = F_J(o,k)
```

`⊕_J` restores native order, merged PD5 and each exit budget. Include
compatible P rows even if I emitted the start or P did not emit it.
Use native J order for C2 also. Do not use an incomplete owned result
unless a complete service certificate covers the missing region.
Older producer generations need independent selection certificates.
Native g4 mixed C5 proves the need: the active budget3 admits depth3,
but omits depth4 from the same raw D packet. The retained budget4
restores both ordered results without another start.

Select each independent region. Same-direction history gives
provenance, not permission or cover. Authorize a retained D region
only for an opposite producer and an exact live request.

| Selected region | Action |
| --- | --- |
| Complete N cover | Native N service; no D read |
| D with a refinable actual | Request refinement; no ancestor read |
| D with no possible progress | Direct opposite read if certified |
| Other required service | Exact family refinement |

A saved N output alone does not prove complete N cover. Check also
residual D, child requests and targets.

`I(q)` is local. Its dormant part contains only the authorized
regions. A precise actual can activate a dormant fiber even if
ordinary C2 has no active entry. Preserve every compatible active
typed permission, including N-derived and control rows. One strict
selected pair is not a complete C5 fiber. If reconstruction is incomplete,
the activation fails the gate.

Use actual raw/layer identities, full PD5 and accessor IDs, not
`PairedDemand` equality alone. Keep raw and NZ1 keys distinct:
native point/summary bound, then complete FLOW normalization, then
C5 in `BlockRunState.retainSummary`. A standalone unnormalized C5
API is not the actor oracle. Use current per-exit cuts.

If activation changes a service fiber, replay its complete raw
result under the new authority or resolve it anew; old C5-filtered
rows are not raw service.

## 4. Summary application

`auth_r(q,e)`: exact selected region e for live request q in run r.
`producer(e)`, `dir(e)`: actual producer run and direction, not read roles.

| Source | Required condition | Read |
| --- | --- | --- |
| Current D | Published in `D_r`, producer r, direction dir(r), native match | CURRENT; ordinary or family query |
| Opposite D | True D in `K_r`, producer < r, dir(e)≠dir(r), auth_r(q,e), Direct(q) | KEEP; D only |
| Other D | Otherwise | None |
| N and saved targets | Native eligibility | Native A1–A3/K8 and current reads |

In particular, `producer(e)<r ∧ dir(e)=dir(r)` implies no D read,
regardless of request epoch. A new epoch is not selection.

```
apply_KEEP(c,m):
    apply native N/target service
    C := exact ordinary C2 in native order
    plan := select current/retained request regions
    bind complete typed authority for C and plan
    register ordinary subscriptions and family query recipients
    execute C
    for each selected request q:
        if complete current authority owns q: query it
        else if Direct(q):
            apply exact reversed D once
            record certified virtual current D and exact parent lineage
        else: refineFamily(q)
    deliver native current and request results in native order
```

Register before fresh publication. Query even if C is empty. Keep
distinct offer occurrences. For a broad STAR request use the native
protected MAY input and CURRENT application/target binding; the
caller effect is D, not an N promotion or PR link. Actual transfer
can publish N service independently. Direct reads give D only.
Use native inverse kind, protection, mark, exclusions, scope and
cut. The virtual current row records the direct service; it is not a
second application to its initiating request. Never re-label an old
row as current.

### Example

```
F prior:  x.* → y.f.[rw], x.* → y.g.[rw]
B caller: y.*
B direct: {y.f.*, y.g.*} × {x.[rw]}   if Direct(q)
caller:   {x.[rw]}
F keep:   {x.* → y.f.[rw], x.* → y.g.[rw]}
```

Keep both original pairs and their projections. Do not create two
PJ starts. The shape alone does not certify no progress. No complete real-project
direct no-progress witness cheaper than owned service is established.
Native g4 B4 pure closure matches at drain, but an immediate reversed
read changes W publication and point order. Thus Direct fails there.

## 5. Exact service

`A(q)`: complete native required service; `O(q)`: exact owned/native
service with complete receipts; `V(q)`: reversed D for the residual
service, with current virtual D.

```
Direct(q) = validOpposite(q) ∧ nativeGuards(q)
            ∧ cert(nativeCompose(O(q),V(q)) ≡ A(q))
Origins(q) = complete typed raw/layer input domain of q
Owned(q) = origins with identical complete authority, actual or scheduled
Missing(q) = Origins(q) − Owned(q)
execute(q) = none                          if Missing(q) = ∅
           = one complete-fiber witness    if |Missing(q)| = 1 and supported
           = exact family transfer         otherwise
refineFamily(q) = execute(q); query complete Origins(q)
F_h = ⋃_q {(o,C5(q,o)) | o∈Missing(q), header(o)=h}
```

Reserve scheduled authority at the actual offer. A reservation is not
a complete service receipt. Share equal origin/fiber service across
requests; keep each exact recipient. An unexecuted deferred request
is an obligation, not an owner. For actual scheduled
caller work `P_q` and a certified prefix transfer `t_q` to the call:

```
G_q = ordinaryC2(I_r, lift(t_q,P_q))
Defer(q) = Missing(q) ⊆ G_q ∧ certNoObserver/Commutation(q)
```

This uses actual admitted pending facts, not guessed future offers.
A cross-owner prefix needs immutable actual enqueue and transport
receipts, not a peek at another actor. Register the request; ordinary
admission can resolve it
without family execution. Otherwise keep native ranked service.
Alternatively, advance guaranteed ordinary service in `G_q` to the
required native rank; later actual offers attach/reuse it. Its origin
must come from `P_q`, never broad geometry. Keep an exact promise of
each later actual ordinary offer. No early future subscription or
additional body execution. This explicit scheduling alternative passes
two native F5 cells; wider scope is open.

```
advanceable(q) = Missing(q) ∩ G_q    # with transport witness
noOrd(q) = Missing(q) − possibleOrd(q)
unknown(q) = Missing(q) − (advanceable(q) ∪ noOrd(q))
```

The ranked batch can contain advanced ordinary authority and one exact
residual family. Every promise must have an actual offer receipt at
completion. A scheduled body is not an actual caller receipt.
A certified partial service can seed the family transfer. Keep all
residual child and caller continuations pending. Partial reversal
does not discharge a request.
`possibleOrd` covers the complete native ordinary input domain; absence
from the current queue is not proof. A `noOrd` region can still have
certified direct service. An unknown region needs exact ranked refinement
or a deferral certificate.
Keep the full paired exit language, not a unary origin projection.
Do not merge conflicting environments or publication epochs. Use
an actual-offer ranked ordinary/family admission batch. Preserve
native work quantum and publication cover epochs. A persistent
ranked family work cursor in the native work stack owns the remaining
graph relation at a yield. Use rank intervals to advance to the next
observable effect or scheduling boundary. Batch pure intervals only
with a commutation/no-observer witness (including graph/graph queues).
Charge actual cursor visits; a logical-step cursor is only a bounded
semantic test, not the R1 cost solution. Deliver
through the native positional caller index, not request arrival order.

Equivalence includes N/D, targets, seeds, child service, handoff,
current and later offers, pending work and continuation order.
A complete commutation/no-observer witness can replace order.
A certificate must already exist: constructive closed-cell witness
or complete actual service receipt. Its stamp includes direction,
forms, inputs, raw/layer, C5/PD5, cuts, N/targets and productive
dependencies. Reuse only with the same stamp or proof of irrelevant
changes. An older same-direction receipt can validate equality,
not give a D read. Do not analyze every origin to decide to skip.

Current typed permissions can require refinement even if the raw D
cannot authorize a direct reversal (Eml: raw mark mask drops during
native guidance projection). Direct needs true selected D provenance
and the inverse guards. Ordinary admission alone is not complete service.

### Family executor

`o`: typed origin (tuple for a compound premise); `x`: fact;
`p`: point. Partition by native semantic header: owner/ports,
FLOW/TAINT, tail, layer, mark, exclusions. Keep paths as coordinates.

```
Cell_p ⊆ Origin × Fact
Delta_p = nativeOffer(Cell_p, newRelation)
lift(t,R) = {(o,z) | (o,x)∈R ∧ z∈t(o,x)}
Raw_t = lift(t, Delta_p)
Exit = nativeC5(Raw_t ⋈ pairedPermissions)
Link ⊆ CallerOrigin × Actual × CalleeOrigin
Resume = nativeApply(Link ⋈ CalleeService)
```

Lift native premise combination, cover, target binding and order
also. Do not form a product of unrelated endpoints. An SCC uses
exact child joins and correlated continuations. Share ordinary and
family authority. Different header classes can need different
transfer laws; field paths are not separate body tasks.

Use the native `FormApplier<P,F>` traversal with a relational
`FactAlgebra`. Each primitive implements the exact native guard and
output relation, including raw point cuts and typed static/scoped
ports. Source-hit and compound state must retain origin support,
not a single flag for the family.
Partition further only where an actual native guard or effect differs.
A singleton result region can use a native primitive witness; this
does not authorize one scalar body execution for every path.

Keep request origin keys in the relation; do not intern one native
initial per matched member. Register one query, not one link per
origin. A genuinely
unresolved singleton header class may use one counted native body
witness for its full fiber, inside the family operation. A header
does not contain a field path. Never split several paths of one
header into singleton body requests. Keep D summary and handoff authority graph-backed. Preserve
actual N records and native order; charge actual N keys. Do not
invent scalar identity order for absent D keys. A bounded comparison
may decode a publication cursor, with all rows/receipts charged;
this does not validate compact publication or handoff.

## 6. Lifetime

```
Dep_r ⊆ (caller fiber, call site, added fact, callee fiber)
Live_r = lfp(X ↦ actualRootRequests_r ∪ actualMatches(Dep_r,X))
Pending_r = {q∈Live_r | no valid complete service receipt(q)}
```

Capture actual calls after permission selection and before
subscription/start. Keep parent origin/layer, caller reference,
stage, added fact, child fiber, actual read/resume and pending
receipts. Propagate actual call/read tokens through transfer, C5 and
cover; at the barrier join with selected parent support, not all
calls of an owner.
Reuse of ordinary service includes its dependency receipts.
A certificate for a skipped body preserves its verified child
requests. Cycles cannot make themselves live.

Resolve live requests by the native cutoff. Equivalent complete
service needs a certificate. Failure at the cutoff fails the gate;
it does not authorize more runs.

```
End_r = nativeEnd_r ∧ Pending_r=∅ ∧ noUnfulfilledPromise_r
        ∧ closedRootedService_r
```

`closedRootedService` requires a certificate of complete service for
all required root/seed continuations at relevant future cuts. Do not
renew a row just to keep it. Dormant K is not a fresh frontier.
Neither empty Pending nor unchanged K permits an early end (PA-K:
nv11 cycles through r101; native ends r21).

## 7. Native gates

[Status](../../status.md) has branch IDs, counts and blind spots.

| Native evidence | Result / limit |
| --- | --- |
| No-PJ / reversal | Delayed g4/g10 lose reports; raw renewal restores reports and scalar growth. g4 B4 detached pure closure exact at drain, immediate direct changes native order; full certificate fails |
| Owned current request | Real Stirling B4 two 56-pair requests, exact full owner service; partial W11.87M→3.22M |
| Compact multi-origin endpoint | Actual nv9 exact native order/state/handoff/next queries, graph D6 pairs/zero D keys or rows |
| Mixed headers / real scope | Eml B4 exact14,824 events. License unequal productive same-header lanes. Conductor observed548/879 groups, barrier ordinary415/606, same-header multi29/213 (max9/23 paths). General mixed/static/scoped graph scope open |
| Ranked cursor | All six first boundaries exact. Native nv9 rank jumps 48→18 advances, other two overlap traces correctly refuse; index cost and graph↔graph batching open |
| Nomination / ordinary scheduling | Combined ranked proof planner passes26/26 reports/end/frontiers,110/110 ESS and both delayed full traces. F5/B6 actual advance/singleton exact order. Common named work +6.04% late; three representation changes reduce excess to +2.008% (FAIL) |
| Native dormant selection | g10 actual F3 D at B6, one local key, F7 report/end. g4 actual ranked B4 D at F5: one local EXACT/NZ1 STAR, full typed native oracle/order exact, F11 report/end101. Virtual diagnostic end11 is not selected (B4 order fails). General selection/end open |
| In-situ lineage | Pure F15/F31 exact; native g10 K7/7, bounded actual child/point support pruning passes; general dependency/lifetime open |

**Tests:** early exact; P2-PJ deep and P2-CURRENT no-route, deep first
F11; delayed and
independent routes; exact dormant reactivation; unequal budgets;
late offers; scoped/block/static/compound/target service; acyclic
natural ends. Zero actual PJ/PR from B4. Compare cheaper no-PJ/no-keep
control. Earlier end only with preserved required service. Report,
cutoff and reference-project wall/RSS gates unchanged.

**Physical metric:** for r≥4 on reduced R1, `M_r` is peak
coexisting explicit scalar demand rows/posts (active typed C5,
D summaries, retained D, PD5 entries, projection/builder and temporaries).
`A_r` counts fresh scalar initial/origin/provider-witness keys, even
without a native start. A fact/output coordinate alone is not an
initial key. Reuse of an existing key is work, not a new key.
Native NORMAL record storage stays in W/RSS, as in the original demand-row gate:

```
M_r,A_r ≤ 30+6r
W_r ≤ C(r+1)^2
C = nextPow2(4 × max_native_onefield,r≥4(W_r/(r+1)^2))
```

`W_r`: fixed materialized counts: dispatch/queue attempts, actual
graph/trie states/arcs, field/key visits/copies, row/header/candidate/
receiver/receipt/descriptor slots. Include imports, retention,
rejection and no-ops. Exclude gauges and diagnostic decoding.
Count actual source owner lifetimes until release or transfer. Inactive
rows still owned by the algorithm count. Wall/RSS cover host heap,
GC and scheduling separately.

Frozen named materialized meter for the reduced grammar:
`r1/materialized-meter-frozen/`. Native one-field late maximum
is 55,190/36; thus C=8,192 (native control only, user-approved
formula). Do not recalibrate for candidates. Pure K+receipt
maximum is 2,241.92. New request paths must use the same units.
Native early work unchanged. Borrowed immutable input removes
10 duplicate guard slots, with exact F15/F31 and unchanged work
maxima. The wider owner ledger gives B4 lower72; atomic I4 lease reduces
it to51, with exact native service. Release the previous I3 driver
owner before the B4 lease. The paired native source-owner test matches
all measured effects; no GC claim. The wider pure gateway inventory
finds three coexisting query lists. Ordered direct grouping removes
the intermediate list and releases the source before delivery. Native
paired tests match 14,228 ordered effects. The complete selected pure
inventory then counts additional actual point/base postings:

| Selected pure | M lower | Cap |
| --- | ---: | ---: |
| Deep B6 | 71 | 66 |
| Deep B10 | 94 | 90 |

The strict M gate fails. Conservative M upper maxima are 175/157
(deep/no-route); A* maxima 43/58 fit all selected cells. Native
one-field control M≥178 at F5 also exceeds its cap. No cap change.
This inventory is for the selected pure grammar, not the general actor.
Exact DAGs can have exponential residuals on other inputs; this
is a reduced-case bound, not a uniform polynomial theorem.

The common-meter ranked planner fails cost (+6.04% late work).
Use one exact current-epoch paired authority handle, not repeated
per-member full-fiber key comparisons. Share the native positional
query; capture source tokens only at actual certified owners. Compact
rank visibility and D publication remain required. Isolated native
tests preserve exact service and reduce ranked W: lazy actual receipt
lookup −0.52%, canonical current-I typed fiber −3.71%. Selective
root tokens reduce retained descriptors by 78.56%. Combined actual
same-source late W: 43,290,611→44,159,783 (+2.008%, FAIL). All
138 semantic outcomes and recorded component orders match. Reuse of
the actual native rank key removes 8,127 duplicate late initial requests
(−0.244% paired ranked work, identical misses). The cost gate stays
open. These are not project cost gates.

| Proof obligation (after native gates) | Property |
| --- | --- |
| Boundary | Exact native F1–F3 and H3 import |
| D archive/read | Exact paired lineage, direction and layer; no stale active union |
| Family | Decode equals native transfer, C5, cover, target and order |
| Direct | Certificate preserves all required current/child service |
| Lifetime | Preserve required demand; no premature completion |

Isolate late executor at driver; share native AP/record arena and
complete joined export. A selected graph scope needs a complete
caller/root/seed/target/record partition and exact native residual
interactions. The current closed pure-root guard does not certify a
mixed same-driver scope. No test combines the exact retained authority and general family
actor across all scopes.
Withdraw failed rules, not their measured component facts. No WI or
Lean before full native gates.

Evidence: `/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/`.
Previous EFS: `two-policy/efs-before-no-pj.md`.
