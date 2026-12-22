# Grouping backward pass outputs

## 21 December 2026

The [getter ablation](../../reports/bidirectional-stirling-get-boundary-20261221.md)
reduced B6 in the settings controller from 2,172,916 to 2,930 steps
with 19,208 distinct five-field paths in both cases. It compared
different F5 handoffs. Leaf equality at a merge does not imply
equality after the next operation.

Test one narrower change. Group adjacent read-only outputs of one
backward unresolved pass for one input. Require identical metadata,
mark and depth. Keep protection, mixed depths and mixed marks out.
Use the normal initial, demand, projection, alias and summary rules.
No promotion or new callee. The control is the existing stage.

Use a native prototype on branch `proto/stirling-pass-grouping-20261221`
at `b2b6289bc`. Compare both B6 engines on the same incoming state.
Inspect the local point stores before release, final summary stores,
explicit next-run demand, decoder starts and later findings. Test
the field limit and summary application separately. Withdraw on a
semantic counterexample or a failed performance gate. The project
in scope is Stirling.

## Results and decision

- The first prototype and native tests are in `22ddc1c2a`.
  Equal-header union alone changes cut and summary kinds in two
  reduced tests. The narrower rule groups only pure RO results of
  one depth and one concrete mark. It preserves all 19,208 paths
  in the reduced repeated getter test.
- On a shared F5 handoff the controller took 2,172,916 steps in
  the control and 17,472 with grouping. All 491 final local cells
  matched. The decoder still took 521,479 steps. The first paired
  project comparison found nine additional outgoing demand rows.
  Repeat with the same grouping policy and isolate the only merge
  outside the controller. Check actual ordinary call admissions.
- The narrower rule has a native counterexample. A call receives
  two field paths. Only one can emit an initial. When grouped,
  both paths can receive a live result. The ordinary pass helper,
  C2 start set and immediate union each gave the expected result.
  The caller after the next call stored an additional field.
  See `PassGroupingSubscriptionTest`.
- Withdraw this rule. It is not WI. The experiment leaves
  production, the spec and the proofs unchanged. Keep the two
  original packet boundaries observable at live subscriptions in
  any future design. The [report](../../reports/bidirectional-stirling-pass-grouping-20261221.md)
  records the controls, counterexamples and limits.

## Controls

The additional launch used the same grouping rule at all eligible
sites, then only in the controller, then at all eligible sites again.
Only `UserService.updateUserSettings` grouped any outputs outside the
controller. Repeating the identical policy changed four demand rows
in `ApiDocService`. All 491 local cells matched. None of the 6,406
controller offers of TAINT to ordinary callees emitted a C2 initial
in any of these B6 engines. The live subscription counterexample
was absent here. All 33 confirmed and three provisional identities
matched the B6 control.

## Completion

The first pair finished B6 and reached the F7 diagnostic timeout.
Building the audit replaced the analyzer JAR before that JVM finished
writing the report. Exclude its SARIF. The fixed-build retry and
the audit used the engine at `043b88468`. The retry took 120.27 s
and 35.62 s in B6. It reproduced the same controller improvement,
with three fewer demand rows in `getExtensionTypes` and one more in
`isMultiInput`. F7 still reached the 120 s diagnostic limit with
the exact decoder start. Its report retained all 33 confirmed
identities. The run-limit policy alone includes provisional results.
The focused suite passed 72 tests, with 11 disabled. No rule is WI.
