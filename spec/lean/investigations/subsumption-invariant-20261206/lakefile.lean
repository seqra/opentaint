import Lake
open Lake DSL

package «si» where

lean_lib ApSpec where
  srcDir := "../.."
  roots := #[`ApSpec.RoAny, `ApSpec.AnyKinds, `ApSpec.AnyKindsOps, `ApSpec.AnyKindsOpsExamples, `ApSpec.SubsumptionInvariant]

@[default_target]
lean_exe si where
  root := `Main
