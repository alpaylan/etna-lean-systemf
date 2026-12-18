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

/-- The correctness proofs about the correct code (`Lib/`). The `Axioms.lean` file is not built;
`lake lean EtnaLean/SystemF/Lib/Axioms.lean` prints the axioms. -/
@[default_target] lean_lib SystemFProofs where
  roots := #[`EtnaLean.SystemF.Lib.FuelCounterexample, `EtnaLean.SystemF.Lib.Typ, `EtnaLean.SystemF.Lib.Env, `EtnaLean.SystemF.Lib.Rel, `EtnaLean.SystemF.Lib.Shift, `EtnaLean.SystemF.Lib.SubTrans, `EtnaLean.SystemF.Lib.Subst, `EtnaLean.SystemF.Lib.Preserve, `EtnaLean.SystemF.Lib.Summary]
