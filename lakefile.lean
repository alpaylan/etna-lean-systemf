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

/-- The bug-quantification proofs: the per-mutant modules (`Variants/`: `Sf` is the base code,
`Sb_<m>` is `Impl.lean` with marauders variant `m` active, `SpecLib<v>` / `Spec<v>` the helpers and
properties over variant `v`, generated, not edited) and the per-mutant claims (`Claims/<m>/`, added
to `globs` by `import_pred_systemf.py` with the first claim). The claims need every variant side by
side, which a single marauders-activated `Impl.lean` cannot give. -/
@[default_target] lean_lib SystemFClaims where
  globs := #[.submodules `EtnaLean.SystemF.Variants, .submodules `EtnaLean.SystemF.Claims]
