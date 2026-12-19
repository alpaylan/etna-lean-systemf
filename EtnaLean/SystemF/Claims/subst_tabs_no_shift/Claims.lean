import EtnaLean.SystemF.Claims.subst_tabs_no_shift.Pred
import EtnaLean.SystemF.Claims.subst_tabs_no_shift.Bridge
import EtnaLean.SystemF.Claims.subst_tabs_no_shift.BS
import EtnaLean.SystemF.Claims.subst_tabs_no_shift.FS
import EtnaLean.SystemF.Lib.Preserve
import EtnaLean.SystemF.Lib.FuelCounterexample
/-!
# SystemF/subst_tabs_no_shift: the claims

* **BS** PROVED (`bug_soundness`, proof in `BS.lean`, over the buggy code's definitions only).
* **FC as written** REFUTED by fuel (`fc_refuted`): a member with a never-compared `deepArr 999`
  annotation on an outer `Abs`.
* **FC modulo fuel** RESTRICTED (`fc_mod_fuel`): `Lib.pstep_preserves_mod_fuel`, for every input.
* **FC under a fuel hypothesis** RESTRICTED (`fc_under_fuel_stability`).
* **FS-checker** PROVED, trivially, for every input (`fs_checker`).
* **FS-step** REFUTED (`fs_step_refuted`); RESTRICTED under `redexBodiesNoTAbs` (`fs_restricted`).
* **FS** REFUTED (`fs_refuted`).
-/

namespace SystemF.Claims.subst_tabs_no_shift
open SystemF Typ Term Env SystemF.Lib.FuelCounterexample

/-! ## Bug soundness -/

/-- **BS**. -/
theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := BS.bug_soundness

/-! ## Fix correctness -/

/-- A member of b (`i = 0`, one `TAbs` in the chain, `A = Arr (TVar 0) Top`) under an outer
`λ_:deepArr 999`, which `getTyp 40` never compares but the reduct's `subCheck 1000` must. -/
def fcWitness : Input :=
  ⟨Abs (deepArr 999)
    (TAbs Top (App (Abs (Arr (TVar 0) Top) (TAbs Top (Var 0))) (Abs (TVar 0) (Var 0))))⟩

theorem fcWitness_valid : Valid fcWitness := by
  unfold Valid; set_option maxRecDepth 200000 in decide

theorem fcWitness_member : member fcWitness = true := by
  set_option maxRecDepth 200000 in decide

theorem fcWitness_prop : SpecSf.prop_SinglePreserve fcWitness.t = some false := by
  set_option maxRecDepth 200000 in decide

/-- **FC as written: REFUTED** (by fuel). -/
theorem fc_refuted : ∃ x, Valid x ∧ member x = true ∧ ¬ Pf x :=
  ⟨fcWitness, fcWitness_valid, fcWitness_member, fun h => h fcWitness_prop⟩

/-- **FC modulo fuel** (RESTRICTED): the base reduct type-checks at the input's type at every large
enough fuel. This is `Lib.pstep_preserves_mod_fuel`; it holds for every input, so b plays no
role. -/
theorem fc_mod_fuel : ∀ x, Valid x → member x = true → ∀ ty t',
    Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
    ∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true :=
  fun x _ _ ty t' hty hst => Lib.pstep_preserves_mod_fuel 40 x.t t' ty hty hst

/-- **FC under a fuel hypothesis** (RESTRICTED): if the base checker's verdict on the reduct is the
same at every fuel `≥ 1000` (fuel 1000 is enough), then `Pf` holds. Again b plays no role. -/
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

/-! ## Fix soundness -/

/-- **FS-checker: PROVED** for every input (trivial component: the mutation is in `subst`, which
the checker never calls). -/
theorem fs_checker : ∀ x, Valid x → member x = false →
    Sb_subst_tabs_no_shift.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  fun x _ _ => FS.fs_checker x

/-- `ΛX<:Top. (λy:Top. ΛZ<:Top. y) (λz:X. z)`: the parameter annotation is `Top`, so it is not a
member; the buggy step leaves `λz:X` pointing at `Z`. -/
def fsWitness : Input :=
  ⟨TAbs Top (App (Abs Top (TAbs Top (Var 0))) (Abs (TVar 0) (Var 0)))⟩

theorem fsWitness_valid : Valid fsWitness := by unfold Valid; decide

theorem fsWitness_member : member fsWitness = false := by decide

theorem fsWitness_pstep :
    Sb_subst_tabs_no_shift.pstep fsWitness.t ≠ Sf.pstep fsWitness.t := by decide

/-- The witness is a collateral change: the steps differ but `P` holds (the reduct's type
`∀X.∀Z. Z→Z` is still below the input's `∀X.∀Z. Top`). -/
theorem fsWitness_P : P fsWitness := by unfold P Etna.Holds; decide

/-- **FS-step: REFUTED**. -/
theorem fs_step_refuted : ∃ x, Valid x ∧ member x = false ∧
    Sb_subst_tabs_no_shift.pstep x.t ≠ Sf.pstep x.t :=
  ⟨fsWitness, fsWitness_valid, fsWitness_member, fsWitness_pstep⟩

/-- **FS: REFUTED** (through its step component). -/
theorem fs_refuted : ∃ x, Valid x ∧ member x = false ∧
    ¬ (Sb_subst_tabs_no_shift.pstep x.t = Sf.pstep x.t ∧
      Sb_subst_tabs_no_shift.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t) :=
  ⟨fsWitness, fsWitness_valid, fsWitness_member, fun h => fsWitness_pstep h.1⟩

/-! ## Quantifying the fix -/

/-- **FS RESTRICTED**: under the syntactic condition `redexBodiesNoTAbs` (no β-redex body has a
`TAbs`), the pair (step, input type) of the buggy code is the base pair; this holds for every
input, valid or not. -/
theorem fs_restricted : ∀ x, Valid x → member x = false → FS.redexBodiesNoTAbs x.t = true →
    Sb_subst_tabs_no_shift.pstep x.t = Sf.pstep x.t ∧
      Sb_subst_tabs_no_shift.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  fun x _ _ h => FS.fs_of_redexBodiesNoTAbs x h

/-- The condition is incompatible with b: b ⊆ ¬`redexBodiesNoTAbs`. -/
theorem member_not_redexBodiesNoTAbs : ∀ x, member x = true → FS.redexBodiesNoTAbs x.t = false :=
  FS.redexBodiesNoTAbs_false_of_member

/-- Factoring: when the steps agree, `P` and `Pf` agree (the checkers are equal). -/
theorem P_iff_Pf_of_redexBodiesNoTAbs (x : Input) (h : FS.redexBodiesNoTAbs x.t = true) :
    P x ↔ Pf x :=
  FS.P_iff_Pf_of_pstep_eq x (FS.pstep_eq_of_redexBodiesNoTAbs x.t h)

/-- The condition is only sufficient: `(λy:Top. ΛZ<:Top. y) (λz:Top. z)` has a `TAbs` in a redex
body, but its argument has no free type variable, so both steps agree. -/
def inexactWitness : Input :=
  ⟨App (Abs Top (TAbs Top (Var 0))) (Abs Top (Var 0))⟩

theorem inexactWitness_facts : Valid inexactWitness ∧ member inexactWitness = false ∧
    FS.redexBodiesNoTAbs inexactWitness.t = false ∧
    Sb_subst_tabs_no_shift.pstep inexactWitness.t = Sf.pstep inexactWitness.t := by
  unfold Valid; decide

/-- A non-member where the steps differ and `P` fails (the blind report's gap group (a): the
argument's leading `TVar` appears only after the argument's own type-application step), so
¬`redexBodiesNoTAbs` ∖ b also contains predicate incompleteness. -/
def gapWitness : Input :=
  ⟨TAbs Top (App (Abs (Arr (TVar 0) (TVar 0)) (TAbs (TVar 0) (Var 0)))
    (TApp (TAbs Top (Abs (TVar 0) (Var 0))) (TVar 0)))⟩

theorem gapWitness_facts : Valid gapWitness ∧ member gapWitness = false ∧ ¬ P gapWitness ∧
    FS.redexBodiesNoTAbs gapWitness.t = false ∧
    Sb_subst_tabs_no_shift.pstep gapWitness.t ≠ Sf.pstep gapWitness.t := by
  unfold Valid P Etna.Holds; decide

end SystemF.Claims.subst_tabs_no_shift
