import EtnaLean.SystemF.Claims.shift_typ_tabs_no_incr.Pred
import EtnaLean.SystemF.Claims.shift_typ_tabs_no_incr.Bridge
import EtnaLean.SystemF.Claims.shift_typ_tabs_no_incr.BS
import EtnaLean.SystemF.Claims.shift_typ_tabs_no_incr.FS
import EtnaLean.SystemF.Lib.Preserve
import EtnaLean.SystemF.Lib.FuelCounterexample
/-!
# SystemF/shift_typ_tabs_no_incr: the claims

* **BS** PROVED (`bug_soundness`, proof in `BS.lean`, over the buggy code's definitions only; the
  reduct has no type at every fuel).
* **FC as written** REFUTED by fuel (`fc_refuted`): a member under an outer `λ_:deepArr 999`.
* **FC modulo fuel** RESTRICTED (`fc_mod_fuel`): `Lib.pstep_preserves_mod_fuel`, for every input.
* **FC under a fuel hypothesis** RESTRICTED (`fc_under_fuel_stability`).
* **FS-checker** PROVED, trivially, for every input (`fs_checker`).
* **FS-step** REFUTED (`fs_step_refuted`); RESTRICTED under `redexesTAbsFree` (`fs_restricted`).
* **FS** REFUTED (`fs_refuted`).
-/

namespace SystemF.Claims.shift_typ_tabs_no_incr
open SystemF Typ Term Env SystemF.Lib.FuelCounterexample

/-! ## Bug soundness -/

/-- **BS**. -/
theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := BS.bug_soundness

/-- `(λy:Top. ΛZ<:Top. y) (ΛX<:Top→Top. λx:X. x x)`: a member (BS is not vacuous). The buggy step
gives `ΛZ<:Top. ΛX<:Top→Top. λx:Z. x x`, where `x : Z <: Top` cannot be applied. -/
def memberExample : Input :=
  ⟨App (Abs Top (TAbs Top (Var 0))) (TAbs (Arr Top Top) (Abs (TVar 0) (App (Var 0) (Var 0))))⟩

theorem memberExample_facts : Valid memberExample ∧ member memberExample = true ∧
    ¬ P memberExample ∧ Pf memberExample := by
  unfold Valid P Pf Etna.Holds; decide

/-! ## Fix correctness -/

/-- `memberExample` under an outer `λ_:deepArr n`, which `getTyp 40` never compares but the
reduct's `subCheck 1000` must. -/
def fcWitness (n : Nat) : Input := ⟨Abs (deepArr n) memberExample.t⟩

/-- **FC as written: REFUTED** (by fuel). -/
theorem fc_refuted : Valid (fcWitness 999) ∧ member (fcWitness 999) = true ∧ ¬ Pf (fcWitness 999) := by
  unfold Valid Pf Etna.Holds
  set_option maxRecDepth 200000 in decide

/-- One arrow less deep, the same member passes the base property: the failure is fuel only. -/
theorem fcWitness_998_Pf :
    Valid (fcWitness 998) ∧ member (fcWitness 998) = true ∧ Pf (fcWitness 998) := by
  unfold Valid Pf Etna.Holds
  set_option maxRecDepth 200000 in decide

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

/-- **FS-checker: PROVED** for every input (trivial component: the mutation is in `shiftTyp`,
which the checker never calls). -/
theorem fs_checker : ∀ x, Valid x → member x = false →
    Sb_shift_typ_tabs_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  fun x _ _ => FS.fs_checker x

/-- `(λy:Top. ΛZ<:Top. y) (ΛX<:Top. λx:X. x)`: not a member (`x` is never used as a function), but
the buggy step leaves `λx:X` pointing at `Z`: Sb gives `ΛZ. ΛX. λx:Z. x`, Sf `ΛZ. ΛX. λx:X. x`. -/
def fsWitness : Input :=
  ⟨App (Abs Top (TAbs Top (Var 0))) (TAbs Top (Abs (TVar 0) (Var 0)))⟩

theorem fsWitness_valid : Valid fsWitness := by unfold Valid; decide

theorem fsWitness_member : member fsWitness = false := by decide

theorem fsWitness_pstep :
    Sb_shift_typ_tabs_no_incr.pstep fsWitness.t ≠ Sf.pstep fsWitness.t := by decide

/-- The witness is a collateral change: the steps differ but `P` holds (the reduct's type
`∀Z.∀X. Z→Z` is below the input's `∀Z. Top`). -/
theorem fsWitness_P : P fsWitness := by unfold P Etna.Holds; decide

/-- **FS-step: REFUTED**. -/
theorem fs_step_refuted : ∃ x, Valid x ∧ member x = false ∧
    Sb_shift_typ_tabs_no_incr.pstep x.t ≠ Sf.pstep x.t :=
  ⟨fsWitness, fsWitness_valid, fsWitness_member, fsWitness_pstep⟩

/-- **FS: REFUTED** (through its step component). -/
theorem fs_refuted : ∃ x, Valid x ∧ member x = false ∧
    ¬ (Sb_shift_typ_tabs_no_incr.pstep x.t = Sf.pstep x.t ∧
      Sb_shift_typ_tabs_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t) :=
  ⟨fsWitness, fsWitness_valid, fsWitness_member, fun h => fsWitness_pstep h.1⟩

/-! ## Quantifying the fix -/

/-- **FS RESTRICTED**: under the syntactic condition `redexesTAbsFree` (in every β-redex, the body
or the argument has no `TAbs`), the pair (step, input type) of the buggy code is the base pair;
this holds for every input, valid or not. -/
theorem fs_restricted : ∀ x, Valid x → member x = false → FS.redexesTAbsFree x.t = true →
    Sb_shift_typ_tabs_no_incr.pstep x.t = Sf.pstep x.t ∧
      Sb_shift_typ_tabs_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  fun x _ _ h => FS.fs_of_redexesTAbsFree x h

/-- The condition is incompatible with b: b ⊆ ¬`redexesTAbsFree`. -/
theorem member_not_redexesTAbsFree : ∀ x, member x = true → FS.redexesTAbsFree x.t = false :=
  FS.redexesTAbsFree_false_of_member

/-- Factoring: when the steps agree, `P` and `Pf` agree (the checkers are equal). -/
theorem P_iff_Pf_of_redexesTAbsFree (x : Input) (h : FS.redexesTAbsFree x.t = true) :
    P x ↔ Pf x :=
  FS.P_iff_Pf_of_pstep_eq x (FS.pstep_eq_of_redexesTAbsFree x.t h)

/-- The condition is only sufficient: `(λy:Top. ΛZ<:Top. y) (ΛX<:Top. λx:Top. x)` has a `TAbs` in
both the redex body and the argument, but no annotation names the argument's `X`, so both steps
agree. -/
def inexactWitness : Input :=
  ⟨App (Abs Top (TAbs Top (Var 0))) (TAbs Top (Abs Top (Var 0)))⟩

theorem inexactWitness_facts : Valid inexactWitness ∧ member inexactWitness = false ∧
    FS.redexesTAbsFree inexactWitness.t = false ∧
    Sb_shift_typ_tabs_no_incr.pstep inexactWitness.t = Sf.pstep inexactWitness.t := by
  unfold Valid; decide

/-- A non-member where the steps differ and `P` fails (the blind report's first gap example: the
occurrence is the argument of an inner redex of the body, which `bodyHit` does not enter), so
¬`redexesTAbsFree` ∖ b also contains predicate incompleteness. -/
def gapWitness : Input :=
  ⟨App (Abs Top (TAbs Top (App (Abs Top (Var 0)) (Var 0))))
    (TAbs (All Top (TVar 0)) (Abs (TVar 0) (TApp (Var 0) (TVar 0))))⟩

theorem gapWitness_facts : Valid gapWitness ∧ member gapWitness = false ∧ ¬ P gapWitness ∧
    FS.redexesTAbsFree gapWitness.t = false ∧
    Sb_shift_typ_tabs_no_incr.pstep gapWitness.t ≠ Sf.pstep gapWitness.t := by
  unfold Valid P Etna.Holds; decide

/-- The blind report's second gap example: the bound has the shape b accepts, and the failure is a
deeper subtyping check on a redirected type argument. -/
def gapWitness2 : Input :=
  ⟨App (Abs Top (TAbs (All (Arr Top Top) (TVar 0)) (Var 0)))
    (TAbs (All Top Top) (Abs (TVar 0) (TApp (Var 0) (TVar 0))))⟩

theorem gapWitness2_facts : Valid gapWitness2 ∧ member gapWitness2 = false ∧ ¬ P gapWitness2 ∧
    FS.redexesTAbsFree gapWitness2.t = false ∧
    Sb_shift_typ_tabs_no_incr.pstep gapWitness2.t ≠ Sf.pstep gapWitness2.t := by
  unfold Valid P Etna.Holds; decide

end SystemF.Claims.shift_typ_tabs_no_incr
