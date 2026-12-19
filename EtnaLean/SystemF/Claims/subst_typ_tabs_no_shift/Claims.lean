import EtnaLean.SystemF.Claims.subst_typ_tabs_no_shift.Pred
import EtnaLean.SystemF.Claims.subst_typ_tabs_no_shift.Bridge
import EtnaLean.SystemF.Claims.subst_typ_tabs_no_shift.BS
import EtnaLean.SystemF.Claims.subst_typ_tabs_no_shift.FS
import EtnaLean.SystemF.Lib.Preserve
import EtnaLean.SystemF.Lib.FuelCounterexample
/-!
# SystemF/subst_typ_tabs_no_shift: the claims

* **BS** PROVED (`bug_soundness`, proof in `BS.lean`, over the buggy code's definitions only).
* **FC as written** REFUTED by fuel (`fc_refuted`): a member with a never-compared `deepArr 999`
  annotation on an outer `Abs`.
* **FC modulo fuel** RESTRICTED (`fc_mod_fuel`): `Lib.pstep_preserves_mod_fuel`, for every input.
* **FC under a fuel hypothesis** RESTRICTED (`fc_under_fuel_stability`).
* **FS-checker** PROVED, trivially, for every input (`fs_checker`).
* **FS-step** REFUTED (`fs_step_refuted`); RESTRICTED under `tyRedexesSafe` (`fs_restricted`).
* **FS** REFUTED (`fs_refuted`).
-/

namespace SystemF.Claims.subst_typ_tabs_no_shift
open SystemF Typ Term Env SystemF.Lib.FuelCounterexample

/-! ## Bug soundness -/

/-- **BS**. -/
theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := BS.bug_soundness

/-- BS is not vacuous: `ΛY<:Top. (ΛX<:Top. ΛZ<:Top. λz:X. z) [Y]` is a valid member (rule (1):
`X` sits under the body's `ΛZ`), and the buggy reduct `ΛY. ΛZ. λz:Z. z` fails `P`. -/
def memberExample : Input :=
  ⟨TAbs Top (TApp (TAbs Top (TAbs Top (Abs (TVar 1) (Var 0)))) (TVar 0))⟩

theorem memberExample_facts : Valid memberExample ∧ member memberExample = true ∧
    ¬ P memberExample ∧ Pf memberExample := by
  unfold Valid P Pf Etna.Holds; decide

/-! ## Fix correctness -/

/-- `memberExample` under an outer `λ_:deepArr n`, which `getTyp 40` never compares but the
reduct's `subCheck 1000` must. -/
def fcWitnessN (n : Nat) : Input :=
  ⟨Abs (deepArr n) (TAbs Top (TApp (TAbs Top (TAbs Top (Abs (TVar 1) (Var 0)))) (TVar 0)))⟩

theorem fcWitness_valid : Valid (fcWitnessN 999) := by
  unfold Valid; set_option maxRecDepth 200000 in decide

theorem fcWitness_member : member (fcWitnessN 999) = true := by
  set_option maxRecDepth 200000 in decide

theorem fcWitness_prop : SpecSf.prop_SinglePreserve (fcWitnessN 999).t = some false := by
  set_option maxRecDepth 200000 in decide

/-- One size smaller, the same member satisfies `Pf`: the failure at 999 is fuel only. -/
theorem fcWitness_998_Pf : member (fcWitnessN 998) = true ∧ Pf (fcWitnessN 998) := by
  unfold Pf Etna.Holds; set_option maxRecDepth 200000 in decide

/-- **FC as written: REFUTED** (by fuel). -/
theorem fc_refuted : ∃ x, Valid x ∧ member x = true ∧ ¬ Pf x :=
  ⟨fcWitnessN 999, fcWitness_valid, fcWitness_member, fun h => h fcWitness_prop⟩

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

/-- **FS-checker: PROVED** for every input (trivial component: the mutation is in `substTyp`,
which the checker never calls). -/
theorem fs_checker : ∀ x, Valid x → member x = false →
    Sb_subst_typ_tabs_no_shift.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  fun x _ _ => FS.fs_checker x

/-- `λa:Top. ΛY<:Top. (ΛX<:Top. ΛZ<:X. λb:(X→Top). a) [Y]` (7 nodes): `X` occurs under the body's
`ΛZ`, at a negative position whose wrong index names `Z`, whose bound is a variable, so it is not
a member. The buggy step turns `λb:(Y→Top)` into `λb:(Z→Top)`. -/
def fsWitness : Input :=
  ⟨Abs Top (TAbs Top (TApp (TAbs Top (TAbs (TVar 0) (Abs (Arr (TVar 1) Top) (Var 1)))) (TVar 0)))⟩

theorem fsWitness_valid : Valid fsWitness := by unfold Valid; decide

theorem fsWitness_member : member fsWitness = false := by decide

theorem fsWitness_pstep :
    Sb_subst_typ_tabs_no_shift.pstep fsWitness.t ≠ Sf.pstep fsWitness.t := by decide

/-- The witness is a collateral change: the steps differ but `P` holds (`Y→Top <: Z→Top` since
`Z <: Y`). -/
theorem fsWitness_P : P fsWitness := by unfold P Etna.Holds; decide

/-- **FS-step: REFUTED**. -/
theorem fs_step_refuted : ∃ x, Valid x ∧ member x = false ∧
    Sb_subst_typ_tabs_no_shift.pstep x.t ≠ Sf.pstep x.t :=
  ⟨fsWitness, fsWitness_valid, fsWitness_member, fsWitness_pstep⟩

/-- **FS: REFUTED** (through its step component). -/
theorem fs_refuted : ∃ x, Valid x ∧ member x = false ∧
    ¬ (Sb_subst_typ_tabs_no_shift.pstep x.t = Sf.pstep x.t ∧
      Sb_subst_typ_tabs_no_shift.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t) :=
  ⟨fsWitness, fsWitness_valid, fsWitness_member, fun h => fsWitness_pstep h.1⟩

/-! ## Quantifying the fix -/

/-- **FS RESTRICTED**: under the syntactic condition `tyRedexesSafe` (every type β-redex has a
closed argument or a `TAbs`-free body), the pair (step, input type) of the buggy code is the base
pair; this holds for every input, valid or not. -/
theorem fs_restricted : ∀ x, Valid x → member x = false → FS.tyRedexesSafe x.t = true →
    Sb_subst_typ_tabs_no_shift.pstep x.t = Sf.pstep x.t ∧
      Sb_subst_typ_tabs_no_shift.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  fun x _ _ h => FS.fs_of_tyRedexesSafe x h

/-- The condition is incompatible with b: b ⊆ ¬`tyRedexesSafe`. -/
theorem member_not_tyRedexesSafe : ∀ x, member x = true → FS.tyRedexesSafe x.t = false :=
  FS.tyRedexesSafe_false_of_member

/-- Factoring: under the condition, `P` and `Pf` agree (the checkers are equal, so there are no
reduct-side checker differences). -/
theorem P_iff_Pf_of_tyRedexesSafe (x : Input) (h : FS.tyRedexesSafe x.t = true) : P x ↔ Pf x :=
  FS.P_iff_Pf_of_pstep_eq x (FS.pstep_eq_of_tyRedexesSafe x.t h)

/-- The condition is only sufficient: `ΛY<:Top. (ΛX<:Top. ΛZ<:Top. λz:Top. z) [Y]` has an open
argument and a `TAbs` in the body, but `X` does not occur, so both steps agree. -/
def inexactWitness : Input :=
  ⟨TAbs Top (TApp (TAbs Top (TAbs Top (Abs Top (Var 0)))) (TVar 0))⟩

theorem inexactWitness_facts : Valid inexactWitness ∧ member inexactWitness = false ∧
    FS.tyRedexesSafe inexactWitness.t = false ∧
    Sb_subst_typ_tabs_no_shift.pstep inexactWitness.t = Sf.pstep inexactWitness.t := by
  unfold Valid; decide

/-- `fsWitness` is in ¬`tyRedexesSafe` ∖ b with a changed step and `P` true: a collateral
change. -/
theorem fsWitness_not_safe : FS.tyRedexesSafe fsWitness.t = false := by decide

/-- Predicate incompleteness (the blind report's gap group (a), nested redexes):
`(ΛW<:Top. (ΛX<:Top. ΛZ<:X. λf:(X→X). f) [W]) [Top]`, the buggy redex inside the body of another
type β-redex. Not a member, `P` fails, `Pf` holds. -/
def gapWitness : Input :=
  ⟨TApp (TAbs Top (TApp (TAbs Top (TAbs (TVar 1) (Abs (Arr (TVar 1) (TVar 1)) (Var 0)))) (TVar 0)))
    Top⟩

theorem gapWitness_facts : Valid gapWitness ∧ member gapWitness = false ∧ ¬ P gapWitness ∧
    Pf gapWitness ∧ FS.tyRedexesSafe gapWitness.t = false ∧
    Sb_subst_typ_tabs_no_shift.pstep gapWitness.t ≠ Sf.pstep gapWitness.t := by
  unfold Valid P Pf Etna.Holds; decide

/-- Predicate incompleteness, another 7-node case: `ΛY<:Top. (ΛX<:Top. ΛZ<:Top. λz:X. z)
[Y] [Top]`, `memberExample`'s redex under a further type application, which b's spine does not
enter. Not a member, `P` fails, `Pf` holds. -/
def gapWitness2 : Input :=
  ⟨TAbs Top (TApp (TApp (TAbs Top (TAbs Top (Abs (TVar 1) (Var 0)))) (TVar 0)) Top)⟩

theorem gapWitness2_facts : Valid gapWitness2 ∧ member gapWitness2 = false ∧ ¬ P gapWitness2 ∧
    Pf gapWitness2 ∧ FS.tyRedexesSafe gapWitness2.t = false ∧
    Sb_subst_typ_tabs_no_shift.pstep gapWitness2.t ≠ Sf.pstep gapWitness2.t := by
  unfold Valid P Pf Etna.Holds; decide

end SystemF.Claims.subst_typ_tabs_no_shift
