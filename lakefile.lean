import Lake
open Lake DSL

package «etna-lean-systemf» where

require «etna-lean-lib» from git "https://github.com/alpaylan/etna-lean-lib" @ "2b07cafe303a10f11518c58ab7f6f67503208d73"

/-- The System F workload: shared declarations, the implementation with its mutants (marauders
variations), the properties, the strategies, and the runner's workload value. -/
@[default_target] lean_lib EtnaLean where
  roots := #[`EtnaLean.SystemF.Base, `EtnaLean.SystemF.Impl, `EtnaLean.SystemF.Props,
    `EtnaLean.SystemF.SpecLib, `EtnaLean.SystemF.Spec, `EtnaLean.SystemF.Strategies,
    `EtnaLean.SystemF.Registry]

/-- The ETNA runner: `lake exe etna SystemF active <property|all> <strategy> [options]`. -/
@[default_target] lean_exe etna where
  root := `Main
