import ApSpec.SubsumptionDelay

/-!
  ApSpec.SubsumptionDelayChecks — the kernel proofs of the T5 hypothesis checks of round 2 that the kernel can do on
  this machine: the run-1 universe, the checks H2 (caller store and result store), H6 and H5
  (spec/subsumption-invariant-proof.md §R4, §R6.2), for the rule set NEW of round 2 (`spec40`, the record) and for the
  law of the last proof round (`spec42`, §R9). A new proof round replaces the `_r42` theorems by theorems for its own
  variant (spec/subsumption-invariant.md §4 step 7).

  `ApSpec` does not import this module: it takes about 4 min per variant and up to 19 GB of memory. Build it alone with

    cd spec/lean && lake build ApSpec.SubsumptionDelayChecks

  The other checks (H1, hF, H3 of run 1, and every check of the restricted F and B universes) are CHECKED by the
  compiled explorer `spec/lean/investigations/subsumption-delay-20261207` (`sd checks`). In the kernel, H1, hF and H3 of
  run 1 stop at the default heartbeat limit (15 min in total); without the limit the process grows until the system
  stops it. One check of the F universe needs more than 14 GB after 6 min.
-/

namespace ApSpec.SubsumptionDelay.Checks

open ApSpec.AnyKindsOps ApSpec.SubsumptionInvariant ApSpec.SubsumptionDelay

set_option maxRecDepth 100000

/-- The run-1 caller facts that can occur (G1: no exclusions). -/
def facts1 : List Row := factsR rc1

/-- The callee rows of every start that these facts and the other callers emit, over the flows of `flowsU`. -/
def rows1 : List Row := rowsU true rc1 facts1 flowsU

/-- H2, caller store: each pair of the caller-store relation keeps the claims. -/
theorem h2_caller_run1 : (h2Fails spec40 .caller true facts1).isEmpty = true := by decide +kernel

/-- H2, result store: each pair of the result-store relation (cover, joins, SA, HZ1) keeps the claims. -/
theorem h2_result_run1 : (h2Fails spec40 .result true facts1).isEmpty = true := by decide +kernel

/-- H6: the summary-store insert keeps every stored row and the new row (`summaryGe`). -/
theorem h6_run1 : (h6Fails true spec40 true rows1).isEmpty = true := by decide +kernel

/-- H5: a summary-store domination keeps the claims of the application, for every caller fact. -/
theorem h5_run1 : (h5Fails true spec40 rc1 facts1 rows1).isEmpty = true := by decide +kernel

/-! ### The law of the last proof round: spec round 42 (LF9 keeps the join; §R9) -/

theorem h2_caller_run1_r42 : (h2Fails spec42 .caller true facts1).isEmpty = true := by decide +kernel

theorem h2_result_run1_r42 : (h2Fails spec42 .result true facts1).isEmpty = true := by decide +kernel

theorem h6_run1_r42 : (h6Fails true spec42 true rows1).isEmpty = true := by decide +kernel

theorem h5_run1_r42 : (h5Fails true spec42 rc1 facts1 rows1).isEmpty = true := by decide +kernel

end ApSpec.SubsumptionDelay.Checks

#print axioms ApSpec.SubsumptionDelay.Checks.h2_caller_run1
#print axioms ApSpec.SubsumptionDelay.Checks.h2_result_run1
#print axioms ApSpec.SubsumptionDelay.Checks.h6_run1
#print axioms ApSpec.SubsumptionDelay.Checks.h5_run1
#print axioms ApSpec.SubsumptionDelay.Checks.h2_caller_run1_r42
#print axioms ApSpec.SubsumptionDelay.Checks.h2_result_run1_r42
#print axioms ApSpec.SubsumptionDelay.Checks.h6_run1_r42
#print axioms ApSpec.SubsumptionDelay.Checks.h5_run1_r42
