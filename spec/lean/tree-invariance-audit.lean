import ApSpec.TreeRefinement
import Lean

open Lean Elab Command

run_elab do
  let env ← getEnv
  for owner in [`ApSpec.TreeCall, `ApSpec.TreeKinds, `ApSpec.ConclusionGrouping, `ApSpec.TreeRefinement] do
    let mut count : Nat := 0
    for (name, _) in env.constants.toList do
      let some index := env.getModuleIdxFor? name | continue
      if env.header.moduleNames[index.toNat]! != owner then continue
      let unexpected := (← collectAxioms name).filter (fun ax => ax != `propext && ax != `Quot.sound)
      unless unexpected.isEmpty do
        throwError "Unexpected axioms for {name} {unexpected}"
      count := count + 1
    if count == 0 then throwError "No declarations audited for {owner}"
    logInfo m!"Audited {count} declarations in {owner}"
