import EtnaLean.SystemF.Claims.tsubst_tvar_over_shift.Pred
import EtnaLean.SystemF.Lib.FuelCounterexample
import EtnaLean.SystemF.Lib.Preserve
/-!
# SystemF/tsubst_tvar_over_shift: fix correctness (FC)

* **As written, refuted by fuel.** `fcWitness n` is a family-1 member of b
  (`(ΛX. ΛY. λx:Y. ΛZ. x) [Top]`, whose body type `∀Y. Y → ∀Z. TVar 1` has a positive inner
  reference) with a `deepArr n` annotation grafted in. The base code types it with `getTyp 40`
  (the deep annotation is never compared) and steps it correctly, but `typeCheck`'s final
  `subCheck 1000` compares the input type with itself and runs out of fuel: `Pf` fails at
  `n = 997` and holds at `n = 996`.
* **Modulo fuel**: `Lib.pstep_preserves_mod_fuel`, for every input; b plays no role.
* **Under a fuel hypothesis**: FC as written, assuming that fuel 1000 is enough for the base
  reduct check whenever some fuel is (b plays no role here either).
-/

namespace SystemF.Claims.tsubst_tvar_over_shift
open SystemF Typ Term Env SystemF.Lib.FuelCounterexample

/-- `(ΛX. ΛY. λx:Y. λy:deepArr n. ΛZ. x) [Top]`. -/
def fcWitness (n : Nat) : Term :=
  TApp (TAbs Top (TAbs Top (Abs (TVar 0) (Abs (deepArr n) (TAbs Top (Var 1)))))) Top

theorem fc_as_written_refuted :
    Valid ⟨fcWitness 997⟩ ∧ member ⟨fcWitness 997⟩ = true ∧ ¬ Pf ⟨fcWitness 997⟩ := by
  unfold Valid Pf Etna.Holds
  set_option maxRecDepth 200000 in decide

/-- The neighbouring size passes: the failure at `997` is fuel only. -/
theorem fcWitness_996_Pf : member ⟨fcWitness 996⟩ = true ∧ Pf ⟨fcWitness 996⟩ := by
  unfold Pf Etna.Holds
  set_option maxRecDepth 200000 in decide

/-- FC modulo fuel. This is `Lib.pstep_preserves_mod_fuel` (with `Sf = Impl`) and holds for every
input: neither `Valid` nor `member` is used. -/
theorem fc_mod_fuel : ∀ x, Valid x → member x = true → ∀ ty t',
    Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
    ∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true :=
  fun x _ _ ty t' hty hst => Lib.pstep_preserves_mod_fuel 40 x.t t' ty hty hst

/-- The fuel hypothesis: if the base reduct check succeeds from some fuel on, it succeeds at the
fixed fuel 1000 (what fails on `fcWitness 997`). -/
def FuelSuffices (x : Input) : Prop :=
  ∀ ty t', Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
    (∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true) →
    Lib.typeCheckN 1000 .Empty t' ty = true

theorem fc_under_fuel : ∀ x, Valid x → member x = true → FuelSuffices x → Pf x := by
  intro x _ _ hfuel
  unfold Pf Etna.Holds SpecSf.prop_SinglePreserve
  cases hty : Sf.getTyp 40 .Empty x.t with
  | none => simp only [ne_eq, reduceCtorEq, not_false_eq_true]
  | some ty =>
    cases hst : Sf.pstep x.t with
    | none => simp [SpecLib.mtypeCheck]
    | some t' =>
      have h := hfuel ty t' hty hst (Lib.pstep_preserves_mod_fuel 40 x.t t' ty hty hst)
      rw [← Lib.typeCheck_eq_typeCheckN] at h
      simp [SpecLib.mtypeCheck, h]

end SystemF.Claims.tsubst_tvar_over_shift
