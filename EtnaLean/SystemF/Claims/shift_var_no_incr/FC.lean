import EtnaLean.SystemF.Claims.shift_var_no_incr.Pred
import EtnaLean.SystemF.Lib.Preserve
import EtnaLean.SystemF.Lib.FuelCounterexample
/-!
# SystemF/shift_var_no_incr: fix correctness

* **FC as written is REFUTED by fuel** (`fc_as_written_refuted`): `fcWitness` is a class-A member
  of b (`λx:deepArr 999. (λp:Top→Top. λq:Top. p) x`, the captured `Var 0` in the reduct denotes
  `q : Top`, which clashes with `p : Top→Top`), valid, and the base code's reduct
  `λx:deepArr 999. λq:Top. x` fails `typeCheck` at fuel 1000 only because comparing `deepArr 999`
  with itself needs fuel 1000 (as in `Lib/FuelCounterexample.lean`).
* **FC modulo fuel** (`fc_mod_fuel`): `Lib.pstep_preserves_mod_fuel` for every input; b plays no
  role.
* **FC under a fuel hypothesis** (`fc_of_fuel_1000_suffices`): if fuel 1000 suffices for the base
  reduct's check whenever all large fuels do, then `Pf` holds (for every input; b plays no role).
-/

namespace SystemF.Claims.shift_var_no_incr
open SystemF Typ Term

/-- `λx:deepArr 999. (λp:Top→Top. λq:Top. p) x`: a member of b of class A with a deep annotation. -/
def fcWitness : Input :=
  ⟨Abs (Lib.FuelCounterexample.deepArr 999) (App (Abs (Arr Top Top) (Abs Top (Var 1))) (Var 0))⟩

theorem fcWitness_valid : Valid fcWitness := by
  unfold Valid
  set_option maxRecDepth 200000 in decide

theorem fcWitness_member : member fcWitness = true := by
  set_option maxRecDepth 200000 in decide

theorem fcWitness_prop_Sf : SpecSf.prop_SinglePreserve fcWitness.t = some false := by
  set_option maxRecDepth 200000 in decide

/-- **FC as written: REFUTED** (by fuel). -/
theorem fc_as_written_refuted : Valid fcWitness ∧ member fcWitness = true ∧ ¬ Pf fcWitness :=
  ⟨fcWitness_valid, fcWitness_member, fun h => h fcWitness_prop_Sf⟩

/-- **FC modulo fuel** (RESTRICTED): the base code's reduct type-checks at the input's type at
every large enough fuel. This is `Lib.pstep_preserves_mod_fuel`; it holds for every input, so
`Valid` and `member` are not used. -/
theorem fc_mod_fuel : ∀ x, Valid x → member x = true → ∀ ty t',
    Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
    ∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true :=
  fun x _ _ ty t' hty hst => Lib.pstep_preserves_mod_fuel 40 x.t t' ty hty hst

/-- **FC under a fuel hypothesis** (RESTRICTED): `Pf x` holds when fuel 1000 suffices for the
base reduct's check whenever every large enough fuel does. -/
theorem fc_of_fuel_1000_suffices (x : Input) (_hv : Valid x) (_hm : member x = true)
    (hfuel : ∀ ty t', Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
      (∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true) →
      Lib.typeCheckN 1000 .Empty t' ty = true) :
    Pf x := by
  unfold Pf Etna.Holds
  simp only [SpecSf.prop_SinglePreserve]
  cases hty : Sf.getTyp 40 .Empty x.t with
  | none => simp
  | some ty =>
    cases hst : Sf.pstep x.t with
    | none => simp [SpecLib.mtypeCheck]
    | some t' =>
      have h := hfuel ty t' hty hst (Lib.pstep_preserves_mod_fuel 40 x.t t' ty hty hst)
      simp only [SpecLib.mtypeCheck, Lib.typeCheck_eq_typeCheckN, h]
      simp

end SystemF.Claims.shift_var_no_incr
