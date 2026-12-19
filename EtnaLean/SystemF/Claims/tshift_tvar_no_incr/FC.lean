import EtnaLean.SystemF.Claims.tshift_tvar_no_incr.Pred
import EtnaLean.SystemF.Lib.FuelCounterexample
import EtnaLean.SystemF.Lib.Preserve
/-!
# SystemF/tshift_tvar_no_incr: fix correctness

**As written: REFUTED by fuel.** `fcWitness` is the shortest ¬P input of the blind report,
`(ΛX<:Top. λx:X. ΛY<:Top. x) [Top]` (a member: `x : X` is used under one more `TAbs`), with a
`deepArr 999` annotation grafted in as an outer `Abs`:
`λz:deepArr 999. (ΛX<:Top. λx:X. ΛY<:Top. x) [Top]`. It stays a valid member (b ignores outer
annotations that are not used). The base code types it at
`deepArr 999 → Top → ∀Y<:Top. Top` and steps it to `λz:deepArr 999. λx:Top. ΛY<:Top. x`, whose final
`subCheck 1000` compares the domain `deepArr 999 <: deepArr 999` with fuel 999, one short (as in
`Lib/FuelCounterexample.lean`). With `deepArr 998` the base property holds.

**Modulo fuel: holds for every input** (`Lib.pstep_preserves_mod_fuel`); b plays no role.

**Under a fuel hypothesis** (fuel 1000 already gives the limit verdict of the reduct's check):
holds, again for every input.
-/

namespace SystemF.Claims.tshift_tvar_no_incr
open SystemF Typ Term Env SystemF.Lib.FuelCounterexample

/-- `λz:deepArr n. (ΛX<:Top. λx:X. ΛY<:Top. x) [Top]`. -/
def fcWitnessN (n : Nat) : Input :=
  ⟨Abs (deepArr n) (TApp (TAbs Top (Abs (TVar 0) (TAbs Top (Var 0)))) Top)⟩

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

/-- **FC under a fuel hypothesis** (RESTRICTED): if fuel 1000 already gives the reduct's check its
verdict at every larger fuel (`typeCheckN n = typeCheckN 1000` for `n ≥ 1000`), Pf holds. The
hypothesis excludes exactly the fuel failures (`fcWitness` violates it); `Valid x` and
`member x = true` are unused. -/
theorem fix_correctness_fuel_saturated (x : Input) (_hv : Valid x) (_hm : member x = true)
    (hfuel : ∀ ty t', Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
      ∀ n, 1000 ≤ n → Lib.typeCheckN n .Empty t' ty = Lib.typeCheckN 1000 .Empty t' ty) :
    Pf x := by
  unfold Pf Etna.Holds Spec.prop_SinglePreserve
  cases hty : Sf.getTyp 40 .Empty x.t with
  | none => simp
  | some ty =>
    cases hst : Sf.pstep x.t with
    | none => simp [SpecLib.mtypeCheck]
    | some t' =>
      obtain ⟨N, hN⟩ := Lib.pstep_preserves_mod_fuel 40 x.t t' ty hty hst
      have h := hN (max N 1000) (Nat.le_max_left _ _)
      rw [hfuel ty t' hty hst (max N 1000) (Nat.le_max_right _ _)] at h
      simp [SpecLib.mtypeCheck, Lib.typeCheck_eq_typeCheckN, h]

end SystemF.Claims.tshift_tvar_no_incr
