import EtnaLean.SystemF.Claims.get_bound_no_shift.Pred
import EtnaLean.SystemF.Lib.FuelCounterexample
import EtnaLean.SystemF.Lib.Preserve
/-!
# SystemF/get_bound_no_shift: fix correctness

**As written: REFUTED by fuel.** `fcWitness` is the smallest member
`(ΛX<:Top. ΛY<:(Top→X). λy:Y. y y) [Top]` (`getBound`'s docstring example; case "`X` covariant in
the bound's result, `A` not a variable") under a term abstraction with a deep, never compared
annotation: `λz:deepArr 999. (ΛX<:Top. ΛY<:(Top→X). λy:Y. y y) [Top]`. The base code types it at
`deepArr 999 → ∀Y<:(Top→Top). Y → Top` and steps it under the `λz`; its final `subCheck 1000`
compares `deepArr 999` with itself at fuel 999, one short (as in `Lib/FuelCounterexample.lean`).
With `deepArr 998` the base property holds (`fcWitnessN_998_prop_base`).

**Modulo fuel: holds for every input** (`Lib.pstep_preserves_mod_fuel`); b plays no role.
-/

namespace SystemF.Claims.get_bound_no_shift
open SystemF Typ Term Env SystemF.Lib.FuelCounterexample

/-- `λz:deepArr n. (ΛX<:Top. ΛY<:(Top→X). λy:Y. y y) [Top]`. -/
def fcWitnessN (n : Nat) : Input :=
  ⟨Abs (deepArr n) (TApp (TAbs Top (TAbs (Arr Top (TVar 0)) (Abs (TVar 0) (App (Var 0) (Var 0))))) Top)⟩

def fcWitness : Input := fcWitnessN 999

/-- One arrow less and the base code's reduct check fits in fuel 1000. -/
theorem fcWitnessN_998_prop_base : Spec.prop_SinglePreserve (fcWitnessN 998).t = some true := by
  set_option maxRecDepth 200000 in decide

theorem fcWitness_valid : Valid fcWitness := by
  unfold Valid
  set_option maxRecDepth 200000 in decide

theorem fcWitness_member : member fcWitness = true := by
  set_option maxRecDepth 200000 in decide

theorem fcWitness_prop_base : Spec.prop_SinglePreserve fcWitness.t = some false := by
  set_option maxRecDepth 200000 in decide

/-- **FC as written: REFUTED** (by fuel). -/
theorem fix_correctness_refuted : Valid fcWitness ∧ member fcWitness = true ∧ ¬ Pf fcWitness :=
  ⟨fcWitness_valid, fcWitness_member, fun h => h fcWitness_prop_base⟩

/-- **FC modulo fuel** (RESTRICTED): on the base code, the reduct of a valid member type-checks at
the input's type for every large enough fuel. `Lib.typeCheckN n` is `Sf.typeCheck` at fuel `n`.
The hypotheses `Valid x` and `member x = true` are unused: this is
`Lib.pstep_preserves_mod_fuel`, true for every input. -/
theorem fix_correctness_mod_fuel (x : Input) (_hv : Valid x) (_hm : member x = true) (ty : Typ)
    (t' : Term) (hty : Sf.getTyp 40 .Empty x.t = some ty) (hst : Sf.pstep x.t = some t') :
    ∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true :=
  Lib.pstep_preserves_mod_fuel 40 x.t t' ty hty hst

end SystemF.Claims.get_bound_no_shift
