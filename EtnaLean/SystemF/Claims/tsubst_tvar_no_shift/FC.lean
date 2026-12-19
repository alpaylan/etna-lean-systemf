import EtnaLean.SystemF.Claims.tsubst_tvar_no_shift.Pred
import EtnaLean.SystemF.Lib.FuelCounterexample
import EtnaLean.SystemF.Lib.Preserve
/-!
# SystemF/tsubst_tvar_no_shift: fix correctness

**As written: REFUTED by fuel.** `fcWitness` is the smallest member
`ΛX<:Top. (ΛY<:Top. λx:X. x) [Top]` with a `deepArr 997` annotation grafted in:
`ΛX<:Top. (ΛY<:Top. λx:X. λy:deepArr 997. y) [Top]`. The buggy checker types it at
`∀X<:Top. TVar 1 → deepArr 997 → deepArr 997` (dangling `TVar 1`), so it is a valid member. The base
code types it at `∀X<:Top. X → deepArr 997 → deepArr 997` and steps it to
`ΛX<:Top. λx:X. λy:deepArr 997. y`, whose final `subCheck 1000` against that type reaches
`deepArr 997 <: deepArr 997` with fuel 997, one short (as in `Lib/FuelCounterexample.lean`).

**Modulo fuel: holds for every input** (`Lib.pstep_preserves_mod_fuel`); b plays no role.
-/

namespace SystemF.Claims.tsubst_tvar_no_shift
open SystemF Typ Term Env SystemF.Lib.FuelCounterexample

/-- `ΛX<:Top. (ΛY<:Top. λx:X. λy:deepArr n. y) [Top]` (`X` is `TVar 1` under `Y`). -/
def fcWitnessN (n : Nat) : Input :=
  ⟨TAbs Top (TApp (TAbs Top (Abs (TVar 1) (Abs (deepArr n) (Var 0)))) Top)⟩

def fcWitness : Input := fcWitnessN 997

/-- One arrow less and the base code's reduct check fits in fuel 1000. -/
theorem fcWitnessN_996_prop_base : Spec.prop_SinglePreserve (fcWitnessN 996).t = some true := by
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

end SystemF.Claims.tsubst_tvar_no_shift
