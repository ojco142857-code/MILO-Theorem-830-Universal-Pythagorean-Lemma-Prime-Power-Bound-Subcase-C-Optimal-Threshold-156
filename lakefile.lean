import Lake
open Lake DSL

package «Teorema830CierreMGGe9» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema830CierreMGGe9» where
  roots := #[`Teorema830CierreMGGe9, `Teorema830CierreMGGe9Verificado]
