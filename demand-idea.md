I 
Current -- EA1

Pros: works?
Cons: reanalyze code when we can't make a demand progress. The worst case of III cons.  
------------------------------------------------------------
II
Keep demand through iterations
Keep the demand refinement set
So, if we have x.[rw], we should record all rw refinements (like f, g). We don't need to analyze twice for the same refinement

Demand edge application: never apply edge, if it can be refined with the fact

Demand edges become reversible

Now, all demand edges will have a refinement tree (after the intersection). When we compute a demand with summary intersection, we know that this summary refines the demand
Note that the normal summaries are always tree leaves
Also note, that all tree edges are marked with concrete field chains pairs (premise refinement, conclusion refinement)

When we select an applicable demand summary for the fact F, we select the closest one from the OPPOSITE demand tree
So, the backward selects only from the forward demand edges and the forward select only from backward demand

We follow tree edges using the fact concrete field chain.
We have 3 options:
1) We reach normal leaf — do nothing, normal edges already applied
2) The latest reached node is demand, and F can refine it — add initial fact, don't apply the edge
3) The latest reached node is demand and F can't refine it (or we have a fact base match, but can't reach the root node) — apply latest reached demand edge (or root edge)

Pros: probably works
Cons: 1) keep all demand edges from all iterations, 2) major redesign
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
