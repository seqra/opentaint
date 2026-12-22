# Stirling unresolved get calls

## 21 December 2026

The [B6 trace](../../reports/bidirectional-stirling-amplification-20261221.md#which-parts-of-the-chain-matter)
shows 2,089,432 steps in the settings controller. Keeping one getter
field reduced this to 3,231. Removing caller aliases reduced it to
282. In the first trace, lines 22828 and 23141 show the reversed
pass outputs for an empty path and a nonempty suffix.

Test a different way to apply the same pass rules. Keep the existing
unresolved identity in the caller. Move the compiled pass stage to a
regular callee with one statement. Use only matching getters in
`SettingsController.updateConnectionsSettings`. Start in F1 so that
the new callee has its own records and demand in later iterations.
Use one callee for identical selected rules and type filters.

Compare caller and callee work, emitted starts, saved reads,
live returns, local paths and confirmed results. Saved records
apply before initial admission. A new callee can change which
records exist. Treat this as a change of semantics. Reject it if
it leaves the multiplication in place or loses required results.

Prototype branch `proto/stirling-get-boundary-20261221` at base
`b2b6289bc`. Measure only Stirling-PDF.

## Results

- The previous model directory was unavailable. The cached model
  under `../benchmarks` has the same source revision and controller
  source. The manifest differs. The inline control reproduced
  all 19,208 five-field map paths.
- Native prototype `37b9a2641` shared one callee across 26 sites.
  B2 retained a NORMAL packet with eight STAR leaves. By B6 there
  were no live getter starts. Saved replay still produced 1,501
  packets. Controller work fell from 2,172,916 to 4,002 steps.
  It retained 9,072 distinct five-field paths during the run.
- All 33 confirmed finding identities matched through B6. Peak
  process RSS rose from 8.80 to 9.38 GiB. Work in B2 increased.
  Do not accept the callee on these results.
- The separate branch `proto/stirling-get-batch-20261221` at
  `f87fe2552` grouped compatible DEMAND TAINT results of one inline
  getter stage in B6. All 272 local group checks passed. The controller
  processed all 19,208 distinct five-field paths in 2,930 steps.
  Separate propagation of the alternatives explains most of the cost.
  A new callee is unnecessary for this reduction.
- The B6 engine took 155.02 s in the control, 40.60 s with the callee
  and 41.36 s with grouping. The grouping launch matched the control's
  findings. Its peak RSS reached 9.50 GiB before grouping started.
  The measured peak fails the gate. The cause of the difference
  remains open.

## Decision

Withdraw both experiments. Neither is WI. Keep production unchanged.
The [experiment report](../../reports/bidirectional-stirling-get-boundary-20261221.md)
gives the measurements, branch revisions and limits. Of the two
mechanisms, inline grouping has the smaller semantic scope. Any
future evaluation needs to check memory under comparable load,
later transfers and results through convergence. The merge check
only establishes local equality.
