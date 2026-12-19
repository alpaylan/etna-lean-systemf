import EtnaLean.SystemF.Claims.tshift_all_no_incr.Pred
import EtnaLean.SystemF.Lib.FuelCounterexample
import EtnaLean.SystemF.Lib.Preserve
/-!
# SystemF/tshift_all_no_incr: fix correctness (FC)

* **As written, refuted by fuel.** `fcWitness n` = `λz:deepArr n. λx:(∀X. X). (ΛY. x) [⊤→⊤]` is
  a member of b (the redex body is the spine variable `x : ∀X<:⊤. X`, and its deciding type `⊤`
  clashes with `⊤→⊤`) with a `deepArr n` annotation grafted onto the spine. The base code types
  it with `getTyp 40` (no comparison of the deep annotation) and steps it correctly, but
  `typeCheck`'s final `subCheck 1000` compares the input type with itself, `deepArr n` included:
  `Pf` fails at `n = 999` and holds at `n = 998`.
* **Modulo fuel**: `Lib.pstep_preserves_mod_fuel` for every input; b plays no role.
* **Under a fuel hypothesis**: FC as written, assuming that fuel 1000 is enough for the base
  reduct check whenever some fuel is (b plays no role here either).
-/

namespace SystemF.Claims.tshift_all_no_incr
open SystemF Typ Term Env SystemF.Lib.FuelCounterexample

/-- `λz:deepArr n. λx:(∀X<:⊤. X). (ΛY<:⊤. x) [⊤→⊤]`. -/
def fcWitness (n : Nat) : Term :=
  Abs (deepArr n) (Abs (All Top (TVar 0)) (TApp (TAbs Top (Var 0)) (Arr Top Top)))

theorem fcWitness_member (n : Nat) : member ⟨fcWitness n⟩ = true := by
  simp [fcWitness, member, spineHit, selfVarRedexBody, binderChain, selfVarAt, selfVarAll,
    decidingType, clash]

theorem fc_as_written_refuted :
    Valid ⟨fcWitness 999⟩ ∧ member ⟨fcWitness 999⟩ = true ∧ ¬ Pf ⟨fcWitness 999⟩ := by
  refine ⟨?_, fcWitness_member 999, ?_⟩
  · unfold Valid
    set_option maxRecDepth 200000 in decide
  · unfold Pf Etna.Holds
    set_option maxRecDepth 200000 in decide

/-- The neighbouring size passes: the failure at `999` is fuel only. -/
theorem fcWitness_998_Pf : member ⟨fcWitness 998⟩ = true ∧ Pf ⟨fcWitness 998⟩ := by
  refine ⟨fcWitness_member 998, ?_⟩
  unfold Pf Etna.Holds
  set_option maxRecDepth 200000 in decide

/-- FC modulo fuel. This is `Lib.pstep_preserves_mod_fuel` (with `Sf = Impl`) and holds for every
input: neither `Valid` nor `member` is used. -/
theorem fc_mod_fuel : ∀ x, Valid x → member x = true → ∀ ty t',
    Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
    ∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true :=
  fun x _ _ ty t' hty hst => Lib.pstep_preserves_mod_fuel 40 x.t t' ty hty hst

/-- The fuel hypothesis: if the base reduct check succeeds from some fuel on, it succeeds at the
fixed fuel 1000 (what fails on `fcWitness 999`). -/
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

end SystemF.Claims.tshift_all_no_incr
