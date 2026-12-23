import Lake
open Lake DSL

package «Teorema1395Filtro5SC10» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema1395Filtro5SC10» where
  roots := #[`Teorema1395Filtro5SC10, `Teorema1395Filtro5SC10Verificado]
