import EtnaLean.SystemF.Claims.tshift_tvar_all.Pred
import EtnaLean.SystemF.Lib.FuelCounterexample
import EtnaLean.SystemF.Lib.Preserve
/-!
# SystemF/tshift_tvar_all: fix correctness (FC)

* **As written: REFUTED by fuel.** `fcWitness` is the checker's shortest ¬P input (a family-A
  member) `λx:∀<:Top.0. (Λ<:Top. x) [∀<:Top.0]` with an outer `λd:deepArr 999` grafted on. It is
  valid and a member (`famA` passes over the outer `λ`). The base code types it at
  `deepArr 999 → (∀<:Top.0) → ∀<:Top.0` and steps it to `λd. λx. x`, whose final `subCheck 1000`
  must compare `deepArr 999` with itself at fuel 999, one short (as in
  `Lib/FuelCounterexample.lean`). With `deepArr 998` the base property holds
  (`fcWitnessN_998_prop_base`), so this is fuel only.
* **Modulo fuel: holds for every input** (`Lib.pstep_preserves_mod_fuel`); b plays no role.
* **Under a fuel hypothesis** (fuel 1000 already gives the reduct check's final verdict): holds,
  again for every input.
-/

namespace SystemF.Claims.tshift_tvar_all
open SystemF Typ Term Env SystemF.Lib.FuelCounterexample

/-- `λd:deepArr n. λx:∀<:Top.0. (Λ<:Top. x) [∀<:Top.0]`. -/
def fcWitnessN (n : Nat) : Input :=
  ⟨Abs (deepArr n) (Abs (All Top (TVar 0)) (TApp (TAbs Top (Var 0)) (All Top (TVar 0))))⟩

def fcWitness : Input := fcWitnessN 999

theorem fcWitness_valid : Valid fcWitness := by
  unfold Valid; set_option maxRecDepth 200000 in decide

theorem fcWitness_member : member fcWitness = true := by
  set_option maxRecDepth 200000 in decide

theorem fcWitness_prop_base : SpecSf.prop_SinglePreserve fcWitness.t = some false := by
  set_option maxRecDepth 200000 in decide

/-- One arrow less and the base code's reduct check fits in fuel 1000. -/
theorem fcWitnessN_998_prop_base : SpecSf.prop_SinglePreserve (fcWitnessN 998).t = some true := by
  set_option maxRecDepth 200000 in decide

/-- **FC as written: REFUTED** (by fuel): a valid member on which the base code fails `P`. -/
theorem fix_correctness_refuted : Valid fcWitness ∧ member fcWitness = true ∧ ¬ Pf fcWitness :=
  ⟨fcWitness_valid, fcWitness_member, fun h => h fcWitness_prop_base⟩

/-- **FC modulo fuel (RESTRICTED)**: the base code's reduct type-checks at the input's type for
every large enough fuel (`Lib.typeCheckN n` is `Sf.typeCheck` at fuel `n`). This is
`Lib.pstep_preserves_mod_fuel`, true for every input: `Valid` and `member` are unused. -/
theorem fix_correctness_mod_fuel (x : Input) (_hv : Valid x) (_hm : member x = true) (ty : Typ)
    (t' : Term) (hty : Sf.getTyp 40 .Empty x.t = some ty) (hs : Sf.pstep x.t = some t') :
    ∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true :=
  Lib.pstep_preserves_mod_fuel 40 x.t t' ty hty hs

/-- **FC under a fuel hypothesis (RESTRICTED)**: if fuel 1000 already gives the base reduct
check's verdict at every larger fuel, the base code satisfies `P`. Holds for every input. -/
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

end SystemF.Claims.tshift_tvar_all
