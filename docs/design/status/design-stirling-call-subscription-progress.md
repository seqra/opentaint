# Which leaves should subscribe at a call?

## 21 December 2026

The [grouping experiment](../../reports/bidirectional-stirling-pass-grouping-20261221.md)
found a native counterexample at a live subscription. One admitted
sibling can subscribe another. The grouped B6 settings controller
made 6,406 TAINT offers, none with starts. Measure the trigger across
Stirling before treating a fixture as evidence of a project cost.

Test one rule in isolation on branch
`proto/stirling-call-subscription-20261221` at `b2b6289bc`. Replay all
saved records and forward saved targets on the original input. Use
the existing demand query and retain its complete set of initial
keys. For live replay and notifications keep only original leaves
whose bounded images emitted an initial. Keep run 1 and explicit
zero-only control unchanged. Do not enable pass grouping.

The [selected policy](../../../spec/analyzer-core.md) retains the
complete offer on any successful emission. This is a semantic change.
Measure mixed offers first, including kinds, marks, cuts and owners.
Test whether a rejected leaf can still read a live row. Withdraw if
the filter loses a required result or has no measured benefit.

## Native investigation

- Reviewed the [earlier measurements](../../reports/bidirectional-selected-call-policy-performance-20261030.md)
  and the current and grouped call paths with three reviewers.
  Earlier logs counted eligible offers. They did not identify which
  accepted offers had leaves without an initial.
- Used a fresh worktree. Added a shadow probe at the ordinary
  restricted boundary. It tracks leaf admissions before key
  deduplication and retains original suffixes after a field cut.
  For each completed run with a mixed offer, the same driver ran
  an ablation from the same incoming state. Only the reference
  engine advanced to the next iteration.
- Through B6, three of 1,020,242 offers would lose a leaf. B6 had
  one in `AuthController.login`. All 573,152 offers from the settings
  method kept the existing decision. B6 steps changed from 2,773,383
  to 2,772,749. The difference is too small to support the proposal.
- The six new native tests passed. One test fixes the two grouped
  copies but shows that the same tree from one copy loses a field.
  A second test loses a NORMAL return path from an actual callee.
  Four tests cover cuts, protection, deduplication, tails and PJ.
  Retaining the eligibility of each original offer passed both
  histories in the copy test. We did not prototype a representation
  for these groups.
- F7 timed out at the 90 s diagnostic limit with no mixed offer
  among 22,024 offers. The reference report matched all 33 confirmed
  finding identities. The combined launch took 565.1 s with 9.87 GiB
  peak RSS. The alternative engines did not advance to the next run.

## Decision

Withdraw the rule. It is not WI. The [report](../../reports/bidirectional-stirling-call-subscription-20261221.md)
includes the counters, native counterexamples, measurements, limits
and reproduction steps. Commit `cb1dc43ab` keeps the prototype and
tests on the diagnostic branch. Removed the temporary worktree.
The production policy and proofs are unchanged.
