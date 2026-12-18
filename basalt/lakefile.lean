import Lake
open Lake DSL

package «etna-lean-systemf-basalt» where

require «etna-lean-systemf» from ".."

require basalt from git "https://github.com/hgoldstein95/basalt" @ "ffca97ec79534b2f75b50058cfb8655a24416920"

/-- The System F workload's properties under Basalt generators (`BasaltSystemF.Gen`,
`BasaltSystemF.Props`). -/
@[default_target] lean_lib BasaltSystemF where
  roots := #[`BasaltSystemF.Gen, `BasaltSystemF.Props]

/-- `lake exe etna_basalt SystemF active <property|all> <strategy> [options]`. -/
@[default_target] lean_exe etna_basalt where
  root := `BasaltSystemF.Main
