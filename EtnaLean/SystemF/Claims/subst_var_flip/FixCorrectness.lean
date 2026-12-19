import EtnaLean.SystemF.Claims.subst_var_flip.Pred
import EtnaLean.SystemF.Lib.FuelCounterexample
import EtnaLean.SystemF.Lib.Preserve
/-!
# SystemF/subst_var_flip: fix correctness (FC)

* **As written: REFUTED by fuel.** `fcFuelWitness` is `λx:deepArr 999. (λy:Top. x) x`, the
  smallest member `λx:Top. (λy:Top. x) x` with the deep annotation of
  `Lib.FuelCounterexample.fuelWitness 999` grafted onto its outer λ. It is valid and a member
  (`x` outruns the redex λ), and the base code's reduct `λx:deepArr 999. x` needs fuel 1001 to be
  compared with the input's type `deepArr 999 → deepArr 999`, so `Pf` fails.
* **Modulo fuel: holds for every input** (`Lib.pstep_preserves_mod_fuel`); `member` plays no role.
* **Under a fuel hypothesis** (fuel 1000 already gives the reduct check's final verdict): holds,
  again for every input.
-/

namespace SystemF.Claims.subst_var_flip
open SystemF Typ Term Env SystemF.Lib.FuelCounterexample

namespace FC

/-- `λx:deepArr 999. (λy:Top. x) x`. -/
def fcFuelWitness : Input := ⟨Abs (deepArr 999) (App (Abs Top (Var 1)) (Var 0))⟩

theorem fcFuelWitness_valid : Valid fcFuelWitness := by
  unfold Valid; set_option maxRecDepth 200000 in decide

theorem fcFuelWitness_member : member fcFuelWitness = true := by decide

theorem fcFuelWitness_prop : SpecSf.prop_SinglePreserve fcFuelWitness.t = some false := by
  set_option maxRecDepth 200000 in decide

end FC

open FC in
/-- **FC as written: REFUTED** (by fuel): a valid member on which the base code fails `P`. -/
theorem fix_correctness_refuted : ∃ x, Valid x ∧ member x = true ∧ ¬ Pf x :=
  ⟨fcFuelWitness, fcFuelWitness_valid, fcFuelWitness_member, fun h => h fcFuelWitness_prop⟩

/-- **FC modulo fuel (RESTRICTED)**: the base code's reduct type-checks at the input's type for
every large enough fuel. From `Lib.pstep_preserves_mod_fuel`; it holds for every input, so
neither `Valid` nor `member` is used. -/
theorem fix_correctness_mod_fuel (x : Input) (_hv : Valid x) (_hm : member x = true) (ty : Typ)
    (t' : Term) (hty : Sf.getTyp 40 .Empty x.t = some ty) (hs : Sf.pstep x.t = some t') :
    ∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true :=
  Lib.pstep_preserves_mod_fuel 40 x.t t' ty hty hs

/-- **FC under a fuel hypothesis (RESTRICTED)**: if fuel 1000 already gives the reduct check's
verdict at every larger fuel, the base code satisfies `P`. Holds for every input. -/
theorem fix_correctness_of_fuel_stable (x : Input) (_hv : Valid x) (_hm : member x = true)
    (hfuel : ∀ ty t', Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
      ∀ n, 1000 ≤ n → Lib.typeCheckN n .Empty t' ty = Lib.typeCheckN 1000 .Empty t' ty) :
    Pf x := by
  unfold Pf Etna.Holds SpecSf.prop_SinglePreserve
  cases hty : Sf.getTyp 40 .Empty x.t with
  | none => simp
  | some ty =>
    cases hs : Sf.pstep x.t with
    | none => simp [SpecLib.mtypeCheck]
    | some t' =>
      obtain ⟨N, hN⟩ := Lib.pstep_preserves_mod_fuel 40 x.t t' ty hty hs
      have h := hN (max N 1000) (Nat.le_max_left _ _)
      rw [hfuel ty t' hty hs _ (Nat.le_max_right _ _)] at h
      simp [SpecLib.mtypeCheck, Lib.typeCheck_eq_typeCheckN, h]

end SystemF.Claims.subst_var_flip
