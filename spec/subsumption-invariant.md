The subsumption must be distributive. If A subsumes B, then f(A) subsumes f(B). 
Consider the entire subsumption rules set as single subsumption relation. 

Write a Lean Proof to ensure that the current subsumption rules are distributive.
The proof scheme:
1) Stay precise in fact/edges definitions (include layer, exclusion and everything we need to match the implementation)
2) Write a Lean definition for the subsumption rules
3) Write a Lean definition for the summary application
4) Generate a set of all possible edges Origin
5) Generate a set of all possible edges F
6) Compute pairwise composition (summary application) for edges from Origin and F, the result set is X
7) Apply subsumption rules to the X, resulting in X'
8) Apply subsumption rules to the Origin, resulting in Origin'
9) Compute pairwise composition (summary application) for edges from Origin' and F, the result set is Y
10) Apply subsumption rules to the Y, resulting in Y'
11) Compare X' and Y', the sets must be equal

To show the invariant violation, provide two edges from Origin and the F edge.
Then restore the code snippet, which produce such an edges wrt the current spec.
