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
| `S_r`, `D_r` | Current service and its D relation. `D_r` is the disjoint union of pre-cover D admissions, D publications, and admitted DemandTargets. |
| `N_<r` | Native saved NORMAL authority |
| `H_r` | Native handoff selection of service, seeds, targets and control |
| `R_r` | Exact C2, transfer, C5, cover and handoff receipts for all retained branches |
| `I_r` | Current typed paired C2/C5 permissions |
| `K_r` | Frozen retained D, exact refinement lineage and call dependencies |
| `Q_r` | Live requests from current permissions or retained opposite D |

```
I_(r+1) = H_r.demand; K_(r+1) = ∅                   for r < 3
I_4 = H_3.demand; K_4 = selectedDOrigins(H_3)
S_r = actual service ∪ authorized virtual D service  for r ≥ 4
I_(r+1) = H_r.demand
G_r = lineage(tag(r,D_r), R_r)                        for r ≥ 4
decodeD(G_r) = tag(r,D_r)
K_(r+1) = retain(K_r) ∪ G_r                          for r ≥ 4
```

Preservation contract at the start of a run:

```
requiredHistory_4 = tag(3, decodeD(selectedDOrigins(H_3)))
requiredHistory_(r+1) = requiredHistory_r ∪ tag(r,D_r)  for r ≥ 4
decodeD(K_r) = requiredHistory_r
decodeD(retain(K_r)) = decodeD(K_r)
decodeSupport(retain(K_r)) = decodeSupport(K_r)
∀ q∈Live_r : requiredService(q) is supplied or remains pending
```

`decodeD(G_r)` gives the demand that run `r` produced. Parent links
refer to the support of that demand. From B4, keep
an admitted D root when actor cover prevents its insertion, and when
actor or handoff cover reduces or removes a stored root. Native cover
selects `H_r`. Capture before cover, as part of the native operation.
Keep the published kind joins and the roots of owners with only a
DemandTarget. Refinement adds child links and leaves each parent D
in its generation. Completed service leaves its D roots available for
future runs. A cover receipt refers to the
edge and its original support. A live request must select the exact
support before it can read the edge.

For native handoff compaction, the final ordered provider roots can
reconstruct the winning cover witnesses. The native selector removes
providers and replaces each dependent witness when its provider leaves.
C2 searches the entry owner across exits. C5 searches the exact exit
in native alternative order. HZ and H1S use their own original bases.
[Native cover bases and tests](../reports/summary-application-project-performance-20261211.md#demand-tree-at-native-handoff)

The B4 archive can keep these bases at their physical producer ports.
A remapped Target also keeps its projected consumer address. The
compactor basis shares just the final winning provider roots in native
order. It can recover both cover witnesses at a later point query.
[Native handoff tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mandatory-cover-bases-20261215/README.md)

During selection, keep each winning provider once per removed origin.
Deleting a provider rechecks its dependents. For an explicit witness
query, replay each native row in order against its final provider basis.
[Native selector differential](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-compact-handoff-witness-20261215/README.md)

Each producer contributes to `G_r` before it seals. Capture native
and compact parent support before result union. Attach it to the
per-port offer and its publication delta, which can be empty.
Final compact authority alone can omit covered offers. The native
capture preserves membership. Selected DATA receipts and FLOW
occurrences cover part of the parent relation. Compact union,
control, and target receipts need the same parent relation.

A DemandTarget receipt links its producer port and premise to the
exact native control winner and its original handoff sources. Keep
the physical producer ports when remapping gives one incoming row.
[Native target receipt tests](../reports/summary-application-project-performance-20261211.md#demand-tree-at-native-handoff)

`I_r` includes all native typed permissions. Keep exact D endpoints,
accessor identities, owner/ports, producer, raw payload and projection.
Store the native reversal from producer ports to consumer ports.
Keep the support for every D in `K_r`, including C5 providers when
result union gives one child. Compute PD5 from the native handoff
projection, including origins that selection removes.
Apply native selection to virtual service. A certified virtual D has
its own producer run and a parent reference. It is not the old row
with a new date.

Let `J_r = H_r.demand`. A physical split can represent `J_r` with
current indexes and retained factor roots. All native queries and
the logical stop test still see `J_r`.

For a selected ROOT DATA product with one root per exit, let `E` be
the common entry trie and `X` the ordered exits of the producer roots.

```text
J_r(owner) = E × X
rank(e, X[j]) = j × |E| + rank_E(e)
```

Keep the joined PD5 with `E`. Native C2 reads this payload. Native C5
visits exits in native order for each matching entry, with each exit's
own budget.

An exit can have disjoint raw roots whose union has the same projected
entry language as other exits. Let `g = g(e,x)` be the root that
supplies pair `(e,x)`.

```text
rank(e,x) = Σ { |E_h| : h precedes g in native order } + rank_(E_g)(e)
```

Keep raw root identities and rebuild the C2 child order at the
queried prefix. A shared entry trie alone cannot give those ranks.
The earlier native seal checks this case at `getNestedProperty`.
[Split-header seal and ordered queries](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/late-actual-b4/README.md)

A semantic split is a separate candidate:

```
P_r ⊆ selectedD(H_r)                    # certified retention only
I_(r+1) = typedView(J_r − P_r, PD5(H_r))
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

Store the refinement tree from [Idea II](../../demand-idea.md) as a
graph of shared immutable roots.

```text
node = (producer, owner, ports, typed relation root)
link = (parent, child, exact support relation root, receipt)
```

A root can keep many paired field chains. Use one receipt for the
family operation and its exact support. Index by owner, ports and
direction. Share equal geometry and keep distinct producer and link
identities.

Keep the provider references at actual C2 selection. At C5, link each
admitted D root to the exact paired support that supplies it before
result union and actor cover. One prepared C5 program can serve
several providers. Keep their support even when the program is shared.
In the native g4 mixed-fiber replay, budget 3 admits the depth-3 child.
The retained budget-4 pair supplies the depth-4 child from the same raw
packet. [Native replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/g4-mixed-fiber/README.md:28)

For a selected source root `o`, let `M_o` be its premise members and
`F_o` its typed result trie. Let `π` be the native guidance projection.
Within one producer generation and physical port, the provider relation
of a selected DATA pair is as follows.

```text
providers(a,b) = { (o,m,f) | m ∈ M_o ∧ f ∈ F_o ∧ π(m)=b ∧ π(f)=a }
```

Index `π(m)` at handoff. Keep a reference to `F_o` with each indexed
member. A precise lookup tests `a` at its exact path in each matching
source trie. It keeps the raw coordinate, including the values that
`π` removes. Construction of this provider index visits the premise
members and creates zero slots per projected pair. Each C5 receipt
still keeps the exact typed child and the corresponding source group.
The Eml trace distinguishes two equal executable fibers from their
unequal provider relations. [Native evidence](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-c5-provider-factors-20261214/README.md)

For each mutation of an admitted producer store, record exact roots `A`
such that `D_before − D_after ⊆ decode(A) ⊆ D_before`. The capture can
keep a whole old root when the store already has its reference. For a
diagonal root keep the geometry and affected mark mask together.

For an actual refinement keep a receipt of the exact selected parent
region, raw output relation, actual C5 admission/cut, cover and selected
child. Capture roots and operation factors at the original transfer
and handoff. Do not repeat C5 to retain them. A direct renewal has the
exact normalized reversal map. Do not infer ancestry from path geometry.
Key each actor offer by its C5 occurrence and output rank. Its producer
receipt keeps the actual cover operand even when the publication delta
is empty. In the Conductor replay, two permission rows support one
such offer. The Stirling replay links a covered offer to both exact F3
handoff roots and its earlier published cover. [Conductor transaction replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-history-scope11-c5-transaction-20261215/README.md) ·
[Stirling source and cover replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-source-transaction-20261215/README.md)

A native FLOW test keeps two such receipts through an empty F5
handoff. Both keep the exact local cover operand and their observed F3
provider support. [Live receipt prototype](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-live-flow-receipts-20261215/README.md)

For a packed C5 occurrence `t` at a physical exit, retain each triple
`(originSupport, typedResult, provider)` before first-result cover. The
origin support is a trie root. The result can use a relative or constant
field map. Attach each actor offer and its publication delta to `t` with
its output rank and typed result region. One offer can refer to several
provider triples. The scoped FLOW replay keeps 164 contributor incidences
in 105 support records.
[Scoped C5 replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-c5-lineage-20261215/README.md)

A DemandTarget receipt keeps the winning typed control row and its
incoming port. Keep the original target producer port separately. A
borrowed ZERO permission can use a different physical port. The native
replay retains both routes through F5.
Conductor F5 shares three B4 ZERO-premise TAINT roots across 12
target receipts. One root is NORMAL. Retain that root as the source
of its selected DATA-to-ZERO control.
[Native target receipts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-target-native-winner-20261215/README.md)

At the barrier, keep contributor links and the support that reconstructs
each archived branch and its authorized C5 fiber. Share physical roots
when their D and support decode equally. Use the existing roots and
receipt factors to reconstruct support.

Stirling-PDF B4 has six distinct raw C5 inputs for one offered-only D
coordinate at `decodeMimeHeader`, entry `2/80`, exit `20`. Share one
child root. Keep the exact raw-input region and its contributor links.
Apply the same rule to the separate relation at exit `80`.
[Native C5 inputs](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-ranked-leaf-flow-20261215/scalar/Stirling-PDF/bidi/console.log:1975) ·
[Second input at the same port](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-ranked-leaf-flow-20261215/scalar/Stirling-PDF/bidi/console.log:2157)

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

At Conductor B4 exit 172, the native prefix walk can insert F3 row 12
before row 13 without rebuilding current DATA rows. Both rows use the
existing start. An end insertion reverses the two native results and
changes publication and CURRENT order. A suffix plan applies only
when the authorized placement follows all current results.
[Native rank and order replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-ranked-scoped-c5-overlay-20261215/README.md)

For the F3 boundary case, the native trial uses this gate:

```text
select(q,e) = single selected older opposite F3 pair(e)
              ∧ q strictly refines entry(e)
              ∧ nativeEmit(e,q) = {raw NORMAL STAR} ∧ raw = NZ1
              ∧ no current C2 start, family recipient, saved reply, or matching saved target
              ∧ no current C5 permission for raw or its EXACT alias
              ∧ fresh unscoped owner key and alias
```

Here F3 is the only older opposite generation. The callee checks
freshness at its native admission rank and binds permission before
body work. The probe shares one history walk per eligible owner in a
run. A later historical generation needs its full archive support.
The gate supplies no decision for that case. The F3 trial restores the
native g10 finding without a named call site or producer nomination.
[Automatic F3 trial](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-automatic-singleton-20261214/README.md)

Bind `F_J(o,k)` before the first raw publication for `k`. Active C2 can
already supply the start. In native g4, the active budget 3 admits the
depth-3 child. The retained budget 4 restores the depth-4 child from the
same raw D packet. The lease gets the permission from `K_5` at an
authorized rank. It matches the full F5 native order and handoff with
one fresh start. In Conductor's scoped B4 replay, restoring
eight F3 rows at one exit restores seven CURRENT callbacks with the
same three starts. Both tests detach known rows from a complete
immediate-opposite input. General selection remains open.
[Native g4 lease](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-tree-mixed-lease-20261215/README.md) ·
[Conductor scoped replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-history-scope11-port172-20261214/README.md)

The g4 receipt check links the budget-4 F5 result to the exact B4
publication and its F3 provider. It uses the authorized H4 rank for
the published branch. [Producer and consumer receipts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-g4-flow-transaction-20261215/README.md)

In the Stirling-PDF F7 replay, the B4 pair changes the joined PD5 and
the C5 result at an existing start. The six C2 admissions stay equal.
Check C5 completeness even when C2 has all the required starts.
[Native scoped replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f7-c5-replay-20261215/README.md)

A reduced descendant offer in the same frozen scope gains an EXACT
FLOW companion when the retained pair joins ambient PD5. Its NZ1 alias
already exists. Keep the joined PD5 local to the authorized request
and compare raw admissions as well as their NZ1 keys.
[Native PD5 counterexample](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f7-pd5-guard-20261215/README.md)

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
| Current D | In the live publication view at the query rank, producer r, direction dir(r), native match | CURRENT; ordinary or family query |
| Opposite DATA D | True DATA D in `K_r`, producer < r, dir(e)≠dir(r), auth_r(q,e), Direct(q) | KEEP; D only |
| Other D | Otherwise | None |
| N and targets | Native eligibility | Native A1–A3/K8 and current reads |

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
At Stirling-PDF B4 `decodeMimeHeader`, entry `1/20` has six strict
origins and 18 physical DATA pairs. The native control records 12
DEMAND and four NORMAL publications at exit −1. A direct D result
requires separate evidence for that NORMAL service and for the child
and publication order. The loaded form reaches `Pattern.matcher`
first and has a later lambda constructor child stage.
[Native ingress and service](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-entry20-native-route-20261215/README.md)

## 5. Exact service

`A(q)` is the ordered native service for `q`. It includes observable
point, publication, and target effects and the exact D contribution to
the tree. `O(q)` is owned service with complete receipts. `V(q)` is
reversed D for the residual service, with current virtual D.

```
Direct(q) = validOpposite(q) ∧ nativeGuards(q)
            ∧ cert(nativeCompose(O(q),V(q)) ≡ A(q))
Origins(q) = complete typed raw/layer input domain of q
Owned(q) = origins with identical complete authority and a native owner
Missing(q) = Origins(q) − Owned(q)
execute(q) = none                          if Missing(q) = ∅
           = one complete-fiber witness    if |Missing(q)| = 1 and supported
           = exact family transfer         otherwise
refineFamily(q) = execute(q); query complete Origins(q)
F_h = ⋃_q {(o,C5(q,o)) | o∈Missing(q), header(o)=h}
```

An admitted origin or a committed native work item can supply ownership.
Only complete service receipts count in `O(q)`. A deferred request keeps
its obligation until the native owner accepts it. Share equal origin and
fiber service across requests and keep each recipient. For an offer across
units, register the caller and replay visible rows before the reservation. Test
`Owned(q)` on the callee actor when it receives that reservation. Use
the exact typed raw key, layer, and complete current C5 authority.

For actual scheduled caller work `P_q` and a certified prefix transfer
`t_q` to the call:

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

For a common raw packet `x` and one premise cut class at a physical
exit, let `Q_x` be the origins that supply `x`. Let `A_i` be the exact
origins admitted by native row `i` and `P_i` its output program.

```text
S_i = Q_x ∩ A_i
V_i = eval(P_i, x)
emit(i,v) = S_i − ⋃ { S_j | j < i ∧ v ∈ V_j }      (v ∈ V_i)
parents(i,v) = S_i × providers(i)                 (v ∈ V_i, layer(v)=D)
```

Evaluate equal programs once. Use raw packet equality to choose the
common region. Raw equality includes the kind. Two measured Conductor
packets with equal `var(41)` geometry have kinds RW and RO. C5 keeps
that difference at both exits. Keep separate supports and ranks for
equal programs.
Apply the cut before result equality, and publish at the native rank.
Keep `parents(i,v)` for every admitted D result. A repeated output can
have empty `emit(i,v)` and nonempty parent support. Store the origin
root with the paired provider reference. The scoped C5 replay retains
164 permission incidences in 105 support records. It tests contributor
resolution separately with two native provider roots.
[Conductor scoped C5 lineage replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-c5-lineage-20261215/README.md)
· [Live C5 inputs and results](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-body-oracle-20261215/native-b4/body.jsonl:1419)

A relative FLOW packet pairs `O+w` with `F+w` for each suffix `w`
in its trie. Let `T` be its origin set and `U` the within-budget
origin set from the native point cut. Keep the relative image on `U`.
For a single cut path `c`, keep `(T − U) × {c}` as a constant image
with the native D kind and mark mask. The two measured Conductor cuts
share one output path. Several cut paths require an exact relation
that still maps each source to its own cut path.
[Native point cut replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-family-point-cut-20261215/README.md)

The Conductor replay carries the constant packet through the observed
moves and C5 at both physical exits. It preserves per-origin order and
the exact mark mask. The live diagnostic also checks three first-call
vectors at their native pops. It uses native scalar starts. General
family cursor scheduling remains open.
[Composed replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-composed-components-20261215/README.md) ·
[Live first-call comparison](../reports/summary-application-project-performance-20261211.md#first-call-at-its-native-pop)

At Conductor B4 `getDynamicTasksSimple`, each of three origins has
the same first statement from target 81. Two observed pops get a
saved return at that call with zero C2 starts. Their later work gives
NORMAL and D at both exits. Share a transfer only on its exact input
and environment. Keep the live C2 ranks and each origin's call and
exit support. Equal frozen C5 authority can have a different live C2
order. In the native packet replay, all 64 distinct packets reach
both exits. Three reach both observed origins. Exact packet reuse
reduces the number of output-program evaluations in this replay.
[Native body and rank comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-body-oracle-20261215/README.md) ·
[Native packet replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-body-c5-replay-20261215/README.md)

A live scoped C5 query uses one packet cache at the actor. It matches
188 ordered native vectors across all three origins. The two exits
share 146 restriction-and-cut evaluations for 292 applicable rows.
Each exit keeps its own provider references and native cover.
[Live C5 comparison and limits](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-live-scoped-c5-20261215/README.md)

The scoped archive pilot stores two maps at the physical producer port.

```text
(raw, NZ1, permission, outputIndex, result) → (selected, first)
(raw, NZ1, offerRank, offer, orderedDelta)   → offeredOrigins
```

The values are origin tries. `permission` includes the paired entry,
exit, budget, row number, and provider roots. `first` controls C5 result
order. `selected` keeps all support, including duplicates. An empty
`orderedDelta` records the actor result. A cover certificate also needs
the native cover basis. `offerRank` is local to the C5 query.
ForkJoin B4 seals both maps at exits 59 and 93. This pilot
receives scalar origin pops. A graph producer with a different raw fact
per origin needs an exact path relation for `raw` and `NZ1`.
[Live archive and limits](../reports/summary-application-project-performance-20261211.md#compact-scoped-c5-demand-history)

The whole-owner FLOW test producer adds two exact paired-root sets to
the native handoff per physical port. One set contains admitted offers.
The other contains visible publications. The seal keeps covered pairs
without expanding the graph. The test contributor archive remains separate.
[Graph handoff test](../reports/summary-application-project-performance-20261211.md#all-demand-custody-from-b4)

The Map archive pilot uses one relative key at each of its two exits.
It stores the origin, raw, and NZ1 prefixes with their typed headers.
Each mask stores suffixes. A suffix reconstructs one origin and its two
packets. The pilot also keeps native arrival order for the selected
calls. Later literal offers use native demand capture.
[Live Map archive check](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-relative-c5-archive-b4/archive-verification.json)

At Map `replaceAll` B4, let `w ∈ {MapValue, Bindings.entries}` and
`f = var(7).lambdaCSArg$0.inputTemplate`.

```text
raw(w) = (This.MapValue.w.*, f.w.*)
C5_8(raw(w)) = C5_16(raw(w)) = f.[wo]
```

Each exit uses its own paired row and budget 2. A shared suffix trie
keeps the input relation. The cut result can use one constant packet
for both origins. The actor records a separate disposition per exit.
For `var(0)` at exit 16, the two NORMAL outputs keep different suffixes.
A separate query admits only the `MapValue` origin. C5 must select on
the correlated path before it shares output.
[Relative C5 inputs and output at exit 8](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-replaceall-b4/conductor/bidi/analyzer.log:12816) ·
[Second origin](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-replaceall-b4/conductor/bidi/analyzer.log:13268) ·
[Separate NORMAL outputs](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-replaceall-b4/conductor/bidi/analyzer.log:12900)

At Map node 12, the first origin publishes before the second origin
offers its call. A live implementation must check each CURRENT return
and each exit permission at its native position. It can reuse the
cut result when the fixed prefix uses the full budget and the first
suffix accessor counts toward the field limit.
[First CURRENT return](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-put-cursor-shadow-b4/conductor/bidi/analyzer.log:12801) ·
[Second CURRENT return](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-put-cursor-shadow-b4/conductor/bidi/analyzer.log:13254)

For a normalized input relation `X`, include the origin in C5 output
equality. Retain both relations at each physical exit.

```text
R_i = { (o,v) | (o,x) ∈ X ∧ o ∈ A_i ∧ v ∈ eval(P_i,x) }
first_i = R_i − ⋃ { R_j | j < i }
```

At two ForkJoin exits, the same `var(41)` cut applies to the `MapValue`
and `inputParameters` origins. `subWorkflowParam` has a compatible raw
path and no entry permission. Its support stays outside the cut result.
[Frozen permission rows](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-live-scoped-c5-20261215/native-b4/body.jsonl:136) ·
[Query with an empty result](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-live-scoped-c5-20261215/native-b4/body.jsonl:5710)

A C5 span is `(port, exit, rankOffset, entries)`. Entry `i` has native
rank `rankOffset + i`. Equal entry vectors can share their storage.
Each span keeps its physical exit and rank. The scoped freeze still
uses scalar scratch at the F3 handoff.
[Native span replay](../reports/summary-application-project-performance-20261211.md#first-call-at-its-native-pop)

The broad ForkJoin `var(31).*` offer reaches the same scope before
the three packed ranks execute. Its frozen FLOW C2 geometry has 17
paths. Six bases share this geometry. The RO paths emit raw EXACT
keys. The WO and RW paths emit raw STAR keys. Keep the raw tail
through ownership and rank selection. Use NZ1 at the native boundary.

```text
typedRequests(q) = nativeStrictMatches(q) mapped to raw C2 keys
pending(q)       = typedRequests(q) − ordinary(q) − ownedRaw(q)
rank(q)          = nativeRequestOrder(q) restricted to pending(q)
readKeys(q)      = ⋃ { {premise(k), NZ1(premise(k))} | k ∈ typedRequests(q) }
```

Read native ranks from the current snapshot. A separate launch
visits the same field branches in a different order. Share typed
entry paths and retain each physical rank and C5 authorizer.
[Wide C2 census and order witness](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-width-census-20261215/README.md)

Use `readKeys(q)` with the native match guards for CURRENT member
selection. Use `pending(q)` for work reservation. Replay visible
native rows before fresh work. Register the caller when all raw
keys already have owners.
[Decider queue and replay witnesses](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/decider-entry-stack.md)

In the Conductor B4 late-no-PJ probe of `GraalJSEvaluator#evaluate`, one
caller selects nine strict requests with one concrete mark and no
ordinary starts. Store the field vectors `A` and `B` for `A × B`. Borrow
each native C5 row by coordinate. All nine rows share one typed static
exit and budget 1. Keep the row identity per coordinate and read both
vectors in the current snapshot order. The full-PJ census gives
ordinary coverage for both offers at this site. The late-no-PJ receipt
also finds all nine raw keys already admitted by the callee. Check
actual KEEP ownership at reservation delivery and register the caller's
CURRENT read.
[Ordered C2 and C5 receipt](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-graal-c2-c5-b4/graal-c2-c5-outcome.json)
· [Ownership receipt](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-graal-ownership-b4/graal-ownership-outcome.json)
· [Full-PJ census](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/project-typed-group-census/conductor-census.txt:96)

At Decider B4 scope `5/235`, three raw EXACT origins visit the same
nodes in the same order across 650 work pops each. The native transfer
`var36.MapValue.* → this.*` carries the selected accessor. Record that
accessor as relative to its origin. Keep literal fields fixed even when
their names equal an origin field. The `getTaskDefinition` request at
node 93 uses a fixed `startDelayInSeconds` field. The request at node 138
carries the origin field. Keep each exact callee premise and its authority.
One return at node 138 carries three literal leaves in one packet. Keep
the packet together for its exact origin support.
The tape matches the ordered typed point and C5 results under that
field map. The call comparison also needs the exact relative callee keys
at node 138. All 18 local CURRENT candidate checks reject. Keep the
native child reads, the three NORMAL publications per origin, and the
admitted D with its support.
[Typed scoped comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-decider-complete-tape-b4/typed-body-comparison.json)

The first-call replay shares FLOW moves and one saved view. It delivers
the saved continuation before the native C2 receipt. The later call
at node 59 gives two C2 starts and then CURRENT returns, including D.
Keep the child call's own selected service and ordered continuations.
[Native first-call windows](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-first-call-20261215/README.md)

For the scoped opposite NORMAL read, let `S_(R,j)` be the origin
support of position `j` in the native discovery of record `R`.

```text
first(R,j) = S_(R,j) − ⋃_(k<j) S_(R,k)
reply(R,j,i) = nativeImage(R,i) restricted to first(R,j)
```

For each first support, emit replies in native output-position order.
A current caller gets its saved replies even when C2 gives it
zero starts. [Conductor native evidence](../reports/summary-application-project-performance-20261211.md#native-descendant-trace)

Use the native `FormApplier<P,F>` traversal with a relational
`FactAlgebra`. Each primitive implements the exact native guard and
output relation, including raw point cuts and typed static/scoped
ports. Source-hit and compound state must retain origin support,
not a single flag for the family.

```text
project_o(image(op, P, E)) = nativeImage(op, project_o(P), E_o)
deliver(Q)                = nativeOrder(visibleEffects(Q))
keepD(Q)                  = ⋃_o tag(o, D_o(Q), support(D_o(Q)))
```

`P` is a packet with origin support. `E_o` is the exact current
environment for origin `o`. `Q` holds the family effects. `D_o(Q)` keeps
admitted D offers, D publications, and admitted DemandTargets.
Share the image only over origins with the same operation and compatible
typed operands. Resolve child calls and commit effects at their native ranks.

For a pure `MicroEdge` in `FormApplier.stage`, reuse the prefix image in
`FamilyFlowPacket.move`. Partition by raw tail before the move. Match
literal fields at their actual positions. A relative suffix can contain
the same field as a literal prefix. Apply the native stage guard, cut,
and point admission in order. Retain the pending sibling images at each
child call. The B4 `Map#replaceAll` request at `2/16` selects
`this.MapValue.{Bindings.entries,MapValue}.*`. Both origins reach `put`
at node 13. One directed edge matches the literal outer `MapValue` and
carries the remaining field to `arg(1)`.
[Scoped offer](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-owned-graal-product/conductor/bidi/console.log:13463) ·
[Native `put` form](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-replaceall-b4/conductor/bidi/analyzer.log:12537)

The focused call cursor keeps the pending frames and the ordered raw
exits at a child, effect, or cut boundary. It resumes at the selected
native child stage. The Decider replay matches 12 native child-reply
suffixes and creates no `InitialAp` in the cursor. The Map test retains
the carried `MapValue` when it consumes the literal `MapValue` prefix.
[Focused cursor tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/family-call-cursor-tests-retry.log)

At the two live Map `put` pops, one cursor evaluation takes 17 moves.
Its projection matches 23 stage outputs, seven raw exits and seven
point candidates per origin in native order. The shadow run also uses
both native starts and their native body work.
[Live Map shadow](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-put-cursor-shadow-b4/shadow-outcome.json)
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
cover. At the barrier, use the selected parent support to determine
live requests. Keep the archived support for every retained D.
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

The original measured M gate fails. A cache of path relations removes
the retained native `Facts` keys. Measured deep B6 and B10 peaks fall
to 54 and 70. All 112 measured cells fit the same caps. The largest
conservative bound is 145 and the full M gate remains open. A* maxima
43/58 fit all selected cells. Native one-field control M≥178 at F5
also exceeds its cap. [Root cache inventory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-root-geometry-cache-20261215/README.md)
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
