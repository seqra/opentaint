import Lake
open Lake DSL

package «sd» where

lean_lib ApSpec where
  srcDir := "../.."
  roots := #[`ApSpec.RoAny, `ApSpec.AnyKinds, `ApSpec.AnyKindsOps, `ApSpec.AnyKindsOpsExamples,
    `ApSpec.SubsumptionInvariant, `ApSpec.SubsumptionDelay]

@[default_target]
lean_exe sd where
  root := `Main
