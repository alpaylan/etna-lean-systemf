import EtnaLean.SystemF.Claims.tsubst_all_no_tshift.Pred
import EtnaLean.SystemF.Lib.FuelCounterexample
import EtnaLean.SystemF.Lib.Preserve
/-!
# SystemF/tsubst_all_no_tshift: fix correctness

**As written: REFUTED by fuel.** `fcWitness` is the smallest member
`ΛX<:Top. (ΛY<:Top. ΛZ<:Top. λx:Y. x) [X]` under an outer `λ_:deepArr 999`, which `getTyp 40`
never compares (`outerHit` passes through `Abs`, so it stays a member). The base code types it at
`deepArr 999 → ∀X. ∀Z. X → X` and steps it to `λ_:deepArr 999. ΛX. ΛZ. λx:X. x`, whose final
`subCheck 1000` against that type reaches `deepArr 999 <: deepArr 999` with fuel 999, one short
(as in `Lib/FuelCounterexample.lean`). With `deepArr 998` it gives `some true`.

**Modulo fuel: holds for every input** (`Lib.pstep_preserves_mod_fuel`); b plays no role.

**Under a fuel hypothesis** (fuel 1000 is enough for the base checker on the reduct): holds for
every input, again from `Lib.pstep_preserves_mod_fuel`.
-/

namespace SystemF.Claims.tsubst_all_no_tshift
open SystemF Typ Term Env SystemF.Lib.FuelCounterexample

/-- `λ_:deepArr n. ΛX<:Top. (ΛY<:Top. ΛZ<:Top. λx:Y. x) [X]`. -/
def fcWitnessN (n : Nat) : Input :=
  ⟨Abs (deepArr n) (TAbs Top (TApp (TAbs Top (TAbs Top (Abs (TVar 1) (Var 0)))) (TVar 0)))⟩

def fcWitness : Input := fcWitnessN 999

/-- One arrow less and the base code's reduct check fits in fuel 1000. -/
theorem fcWitnessN_998_prop_base : SpecSf.prop_SinglePreserve (fcWitnessN 998).t = some true := by
  set_option maxRecDepth 200000 in decide

theorem fcWitness_valid : Valid fcWitness := by
  unfold Valid
  set_option maxRecDepth 200000 in decide

theorem fcWitness_member : member fcWitness = true := by
  set_option maxRecDepth 200000 in decide

theorem fcWitness_prop_base : SpecSf.prop_SinglePreserve fcWitness.t = some false := by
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

/-- **FC under a fuel hypothesis** (RESTRICTED): if the base checker's verdict on the reduct is the
same at every fuel `≥ 1000` (fuel 1000 is enough), then `Pf` holds. b plays no role. -/
theorem fix_correctness_under_fuel_stability (x : Input) (_hv : Valid x) (_hm : member x = true)
    (hfuel : ∀ ty t', Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
      ∀ n, 1000 ≤ n → Lib.typeCheckN n .Empty t' ty = Lib.typeCheckN 1000 .Empty t' ty) :
    Pf x := by
  unfold Pf Spec.prop_SinglePreserve
  cases hty : Impl.getTyp 40 .Empty x.t with
  | none => simp [Etna.Holds]
  | some ty =>
    cases hst : Impl.pstep x.t with
    | none => simp [Etna.Holds, SpecLib.mtypeCheck]
    | some t' =>
      obtain ⟨N, hN⟩ := Lib.pstep_preserves_mod_fuel 40 x.t t' ty hty hst
      have h := hN (max N 1000) (Nat.le_max_left _ _)
      rw [hfuel ty t' hty hst _ (Nat.le_max_right _ _)] at h
      simp [Etna.Holds, SpecLib.mtypeCheck, Lib.typeCheck_eq_typeCheckN, h]

end SystemF.Claims.tsubst_all_no_tshift
