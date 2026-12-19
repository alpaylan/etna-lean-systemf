import EtnaLean.SystemF.Claims.shift_var_all.Pred
import EtnaLean.SystemF.Lib.FuelCounterexample
import EtnaLean.SystemF.Lib.Preserve
/-!
# SystemF/shift_var_all: fix correctness (FC)

**FC as written** (`∀ x, Valid x → member x = true → Pf x`) is REFUTED by fuel: `fcFuelWitness 999`
grafts the deep annotation `deepArr 999` of `Lib/FuelCounterexample.lean` onto the inner `λ` of
the body of a member of b. b only reads the head constructor of that annotation (`Arr`), so it
stays a member; the base code's reduct `λ:Top. λ:deepArr 999. …` has the type `Top → deepArr 999 → …`,
and the final `subCheck 1000` against the input's type `Top → deepArr 999 → Top` runs out of fuel
comparing `deepArr 999` with itself (`fcFuelWitness 998` passes).

**FC modulo fuel** (RESTRICTED) is `Lib.pstep_preserves_mod_fuel` for every input; b plays no role.
-/

namespace SystemF.Claims.shift_var_all
open SystemF Typ Term SystemF.Lib.FuelCounterexample

/-- `(λf:Top. λg:deepArr n. f) (ΛX<:(∀Y<:Top. Y). λx:X. x [Top])`. -/
def fcFuelWitness (n : Nat) : Input :=
  ⟨App (Abs Top (Abs (deepArr n) (Var 1)))
    (TAbs (All Top (TVar 0)) (Abs (TVar 0) (TApp (Var 0) Top)))⟩

theorem fc_as_written_refuted :
    Valid (fcFuelWitness 999) ∧ member (fcFuelWitness 999) = true ∧ ¬ Pf (fcFuelWitness 999) := by
  unfold Valid Pf Etna.Holds
  set_option maxRecDepth 200000 in decide

/-- The neighbouring size passes, so the failure above is the fuel bound. -/
theorem fc_fuelWitness_998_holds : Pf (fcFuelWitness 998) := by
  unfold Pf Etna.Holds
  set_option maxRecDepth 200000 in decide

/-- FC modulo fuel: for every input (b is not used), the base code's reduct type-checks at the
input's type for every large enough fuel. `Sf.getTyp` / `Sf.pstep` are `Impl.getTyp` /
`Impl.pstep` (`Sf` exports `Impl`), and `Lib.typeCheckN n` is `Impl`'s `typeCheck` at fuel `n`. -/
theorem fc_mod_fuel (x : Input) (_hv : Valid x) (_hm : member x = true) (ty : Typ) (t' : Term)
    (hty : Sf.getTyp 40 .Empty x.t = some ty) (hst : Sf.pstep x.t = some t') :
    ∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true :=
  Lib.pstep_preserves_mod_fuel 40 x.t t' ty hty hst

end SystemF.Claims.shift_var_all
