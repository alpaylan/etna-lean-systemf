import EtnaLean.SystemF.Lib.FuelCounterexample
import EtnaLean.SystemF.Lib.Preserve
/-!
# System F correctness: summary

For the correct code (`Impl` with no mutant active, `getBound` shifting the bound):

**REFUTED at the fixed fuel.** `SinglePreserve` and `MultiPreserve` as written are false:
`Lib/FuelCounterexample.lean` gives closed terms on which they are `some false`, checked by
`decide` (`prop_SinglePreserve_fuelWitness_999`, `prop_MultiPreserve_fuelWitness_999`,
`prop_SinglePreserve_innerFuelWitness_1000`, `prop_MultiPreserve_innerFuelWitness_1000`; the
neighbouring sizes `_998` / `_999` are `some true`). The cause is the fuel of `typeCheck`
(`getTyp 1000` and `subCheck 1000`): the input is typed with `getTyp 40`, which never compares the
annotations it does not have to, while the reduct's check spends fuel on the depth of those types.
`singlePreserve_refuted` and `multiPreserve_refuted` restate this.

**PROVED modulo fuel.** With `typeCheckN n` the `typeCheck` of `Impl` at fuel `n`
(`typeCheck = typeCheckN 1000`, `typeCheck_eq_typeCheckN`), a well-typed term's reduct
type-checks at the input's type for every large enough fuel, whatever fuel typed the input
(`pstep_preserves_mod_fuel`, `multistep_preserves_mod_fuel`, in `Lib/Preserve.lean`). Hence every
`some false` of the properties is a fuel failure only: the same reduct is accepted at every fuel
from some `N > 1000` on (`prop_SinglePreserve_false_fuel`, `prop_MultiPreserve_false_fuel`).

The proof is about the actual `Impl` definitions: fuel-free relations `Sub` / `Promote` / `Typed`
with one rule per clause of `subCheck` / `promoteTVar` / `getTyp`, proved sound and complete for
them (`Lib/Rel.lean`), then POPLmark 1A-style metatheory on the relations: weakening
(`Lib/Shift.lean`), reflexivity, transitivity and narrowing (`Lib/SubTrans.lean`), type and term
substitution up to subtyping (`Lib/Subst.lean`), and preservation of `pstep` and `multistep` up
to subtyping (`Lib/Preserve.lean`). Axioms: `Lib/Axioms.lean`.
-/

namespace SystemF.Lib
open SystemF SystemF.Spec SystemF.Lib.FuelCounterexample

theorem singlePreserve_refuted : ∃ t, prop_SinglePreserve t = some false :=
  ⟨fuelWitness 999, prop_SinglePreserve_fuelWitness_999⟩

theorem multiPreserve_refuted : ∃ t, prop_MultiPreserve t = some false :=
  ⟨fuelWitness 999, prop_MultiPreserve_fuelWitness_999⟩

end SystemF.Lib
