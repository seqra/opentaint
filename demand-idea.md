I 
Current -- EA1

Pros: works?
Cons: reanalyze code when we can't make a demand progress. The worst case of III cons.  
------------------------------------------------------------
II

Use the native handoff through F3. Keep all later demand and its
support in the demand tree.

```text
treeD_r = ∅                                                   (1 ≤ r ≤ 3)
treeD_4 = tag(F3, selectedD(H3))
treeD_(r+1) = treeD_r ∪ tag(r, admittedOffers_r ⊎ publications_r ⊎ demandTargets_r)  (r ≥ 4)
activeD_(r+1) = H_r.demand                                      (r ≥ 4)
```

`⊎` keeps the event type on each member. `admittedOffers` includes every
post-C5 D offer before actor cover.
Keep it even if no row is published. Seal the generation even when the
active handoff is empty. Refinement keeps the parent demand and adds its
children. Record the exact paired field chains and all contributor links
before result union. A NORMAL leaf records the service it supplies.

A live request selects exact compatible regions from the opposite tree.
Apply native CURRENT publications from this run. Select an operation
for each region.

1. Reuse service that covers the complete request.
2. Refine the exact family if service is still required.
3. Reverse an authorized demand region if it has a complete direct-service certificate.

For `x.* → y.f.[rw]` and `x.* → y.g.[rw]`, retain both branches when
the caller receives `x.[rw]` once. Share the tree so retention requires
no per-field analysis. See [R1 KEEP](spec/summary-application.md#61-known-risk-r1-demand-growth-in-recursion-with-several-branch-fields-open-design-campaign).
---------------------------------------------------------------
III
Same as now, but when we have no applicable summary, we search for relevant demand edges (probably more precise than the fact)
We:
1) Analyze the demand edge with * refinement. This will preserve the demand edge for the future iteration
2) Apply the result edge as an opposite

Pros: probably works
Cons: reanalyze the x.f.[rw] demand for the x.* fact as x.f.* . We still have no enough context info, but we perform wotk just to preserve the demand edge 
--------------------------------------------------------------

The general direction:
1) We already can apply opposite N summary with the deeper field chains
2) It seems that we need similar mechanism for the demand edges
3) We should somehow keep demand edges (transitive for all calles), but we don't want to reanalize the code
