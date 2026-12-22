# Do input trees implement a set of paths?

## 21 December 2026

The [earlier run](../../reports/bidirectional-stirling-call-subscription-20261221.md)
found three mixed inputs. Each let a path with no C2 start enter a live
subscription. The previous recommendation to preserve packet boundaries
assumed that those boundaries were semantic. Test the stated invariant
that the sender can choose any partition of a set of annotated paths.

Use a fresh branch `proto/stirling-tree-invariance-20261221` based on
`b2b6289bc`. Compare the production caller store, callee starts and caller
exit under whole, separate, reversed and overlapping deliveries. Use
ordinary replay and late notification. Audit the observed Stirling
decisions in shadow mode. Check separately for packet-dependent access
kinds at a cut and at row application. Keep pass grouping off.

## Results

- Three reviewers examined the contracts, native calls and access
  kinds. The [core contract](../../../spec/analyzer-core.md) keeps
  an entire accepted offer. The [single-path algorithm](../../../spec/summary-application.md#L189)
  ends the live read for any leaf with no C2 start. The user requires
  a tree to implement the set of paths. Use the single-path rule as
  the reference.
- Identical inputs changed the caller store and exit under the
  unmodified runtime. The 20-case native comparison kept all start
  sets equal. An exact sink on the return field changed the confirmed
  report. Restricting only enrollment to emitting leaves removed
  this dependence.
- Even with both inputs admitted, early replay and late notification
  changed one output kind. Applying only the matched leaves separately
  removed that difference. Tests also found cross-mark effects from
  an excluded mark and a disjoint-path field cut.
- The Stirling shadow launch compared 3,195 multi-path offers.
  All initial sets agreed. Three subscriptions admitted extra leaves.
  None matched live rows or targets. All 33 confirmed identities and
  three provisional identities matched the inline control through B6.
  The command took 393.1 s with 9.57 GiB peak RSS.
- Aggregate conflict counts could not distinguish a valid join at
  one position from an effect on an unrelated output. A second
  launch through B4 compared output maps directly. All 149 agreed.
  The same probe detected the failing tests. This launch took
  202.5 s with 9.65 GiB peak RSS.
- The [report](../../reports/bidirectional-stirling-tree-invariance-20261221.md)
  gives the reproduction steps and limits. Commits `431532524` and
  `2472cfea4` keep the diagnostic code and tests. The final focused
  suite passed 60 tests, including 11 new tests, with five disabled.
  Removed the temporary worktree.

## Decision

Withdraw the earlier recommendation to preserve offer boundaries
as semantic input. Keep separate cases for ordinary enrollment,
row application and cuts. No production repair has passed the
design gate. No WI classification, proof or spec change.
