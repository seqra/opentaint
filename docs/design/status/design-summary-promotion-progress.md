# Summary promotion progress

21 December 2026. Start from the [Stirling amplification trace](../../reports/bidirectional-stirling-amplification-20261221.md).
The proposal changes the live summary view. For one premise, promote
an RO ANY parent with an RW ANY child to an RW ANY parent. Retain
the native relation for the next handoff.

## Plan

- Check for equal premise, scope, exit, base, mark, exclusions, layer
  and protection. Count one field separately from longer suffixes.
- Trace the producer before a summary reaches subscribers. Keep
  instruction outputs separate. The first archived B6 trace shows
  RO ancestors and deeper RW paths at the provider getters (lines
  23266, 23327, 23381–23384 and 23413–23416). It does not show
  whether those paths reach the summary index together.
- Use the existing split between the publication index and the
  admitted summary store. Compare live deltas and current starts.
  Check the handoff of the full run. Earlier publications cannot be
  retracted. Callers can also send back different native outputs.
- Check the forward key rule on a reduced example. A read-only
  summary can transfer a NORMAL taint. An RW replacement loses the
  read-only guarantee. Reject the rule if this loses a needed
  result or if the cost does not pay for itself.

Prototype `proto/stirling-summary-promotion-20261221` starts at
`b2b6289bc`. The real-project test uses only Stirling-PDF.

## What the first checks show

- The earlier [ablation](../../reports/bidirectional-stirling-amplification-20261221.md)
  changed 26 reversed setter results from RO to RW. Work fell from
  2,089,432 to 1,684 steps in the settings method. Those changes
  took place before the map reads. They do not measure promotion at
  an exit.
- The archived call trace accounts for 5,986,721 terminal offers.
  The local transfer made 5,542,685. Reversed reads of saved rows
  made 443,470 and other saved reads made 566. This leaves no offer
  from a live return in that trace.
- The native tests for [K1](../../../spec/any-kinds.md) show that the
  live change can replace a NORMAL exact start with a DEMAND start.
  Each test fixes demand across both versions. Preserving the
  publisher's rows alone cannot guarantee the same work in callers.
  This proposal changes transfer semantics.

## Native result

The [report](../../reports/bidirectional-stirling-summary-promotion-20261221.md)
gives the single Stirling-PDF launch and reproduction steps.
The prototype uses the existing live index and handoff store.
All 73 focused tests passed. They include both orders of arrival,
early and late delivery, and the change to caller starts.

- B4 had no matches in the controller. B6 retained 345,744
  immediate pairs at local instruction outputs. The controller
  sent two summary packets with zero qualifying pairs.
- The B6 replay promoted 43 parents elsewhere. It admitted the
  same 877 starts, kept the same settings workload and sent 22
  fewer explicit demand rows to the handoff comparison.
- Both F7 attempts reached the 90-second limit. The decoder sent
  no summary batch in either window. Loop output restriction during
  saved replay appeared in 84.0% and 81.8% of worker samples.

## Decision

Withdraw the live rule. It does not meet the workload objective.
Keep the current store rules. The isolated diagnostic is commit
`a98252bd5`. No rule is WI. The work stops before a full performance
comparison, proof or change to the specification.
