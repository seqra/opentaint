import ApSpec.TreeImplementation
import Lean

open Lean Elab Command

run_elab do
  let env ← getEnv
  let owners := [`ApSpec.TreeAdmissionImpl, `ApSpec.TreeBucketsImpl, `ApSpec.TreeCoverImpl,
    `ApSpec.TreeTransferImpl, `ApSpec.ConclusionGroupingImpl, `ApSpec.TreeImplementation]
  let mut counts : NameMap Nat := {}
  for (name, _) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[index.toNat]!
    unless owners.contains owner do continue
    let unexpected := (← collectAxioms name).filter (fun ax => ax != `propext && ax != `Quot.sound)
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name} {unexpected}"
    counts := counts.insert owner (counts.getD owner 0 + 1)
  for owner in owners do
    let some count := counts.find? owner | throwError "No declarations audited for {owner}"
    logInfo m!"Audited {count} declarations in {owner}"
