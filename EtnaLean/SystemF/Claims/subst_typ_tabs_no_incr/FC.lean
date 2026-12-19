import EtnaLean.SystemF.Claims.subst_typ_tabs_no_incr.Pred
import EtnaLean.SystemF.Lib.FuelCounterexample
import EtnaLean.SystemF.Lib.Preserve
/-!
# SystemF/subst_typ_tabs_no_incr: fix correctness

* **FC as written** is refuted by fuel: `fcWitness 999` is a member of b (an outer `λ` with the
  `deepArr 999` annotation of `Lib/FuelCounterexample.lean`, around the member
  `(ΛX<:⊤. ΛZ<:⊤. λz:Z. z) [⊤]`, case 2 of b) on which the base code's reduct check runs out of
  fuel 1000: `subCheck 1000` must compare `deepArr 999` with itself under one arrow. At depth 998
  the same term passes (`fcWitness_998_Pf`), so the failure is fuel only. `member` never looks at
  the prefix annotations, so b does not exclude such inputs.
* **FC modulo fuel** holds for every input, member or not (`Lib.pstep_preserves_mod_fuel`); b plays
  no role in it.
* **FC under a fuel hypothesis**: if the base checker's verdict on the reduct does not change from
  fuel 1000 on, `Pf` holds (again for every input).
-/

namespace SystemF.Claims.subst_typ_tabs_no_incr.FC
open SystemF Typ Term SystemF.Claims.subst_typ_tabs_no_incr SystemF.Lib.FuelCounterexample

/-- `λd:deepArr n. (ΛX<:⊤. ΛZ<:⊤. λz:Z. z) [⊤]`. -/
def fcWitness (n : Nat) : Input :=
  ⟨Abs (deepArr n) (TApp (TAbs Top (TAbs Top (Abs (TVar 0) (Var 0)))) Top)⟩

/-- **FC as written: REFUTED** (by fuel). -/
theorem fc_refuted : Valid (fcWitness 999) ∧ member (fcWitness 999) = true ∧ ¬ Pf (fcWitness 999) := by
  unfold Valid Pf Etna.Holds
  set_option maxRecDepth 200000 in decide

/-- One arrow less deep, the same member passes the base property. -/
theorem fcWitness_998_Pf :
    Valid (fcWitness 998) ∧ member (fcWitness 998) = true ∧ Pf (fcWitness 998) := by
  unfold Valid Pf Etna.Holds
  set_option maxRecDepth 200000 in decide

/-- **FC modulo fuel** (RESTRICTED): on every valid member, the base reduct type-checks at the
input's base type at every large enough fuel. This holds for every input; b is not used. -/
theorem fc_mod_fuel : ∀ x, Valid x → member x = true → ∀ ty t',
    Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
    ∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true :=
  fun x _ _ ty t' hty hst => Lib.pstep_preserves_mod_fuel 40 x.t t' ty hty hst

/-- **FC under a fuel hypothesis** (RESTRICTED): if the base checker's verdict on the reduct is the
same at every fuel `≥ 1000` (fuel 1000 is enough), then `Pf` holds. b plays no role. -/
theorem fc_under_fuel_stability (x : Input) (_ : Valid x) (_ : member x = true)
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

end SystemF.Claims.subst_typ_tabs_no_incr.FC
