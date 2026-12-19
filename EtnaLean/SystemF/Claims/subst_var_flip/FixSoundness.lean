import EtnaLean.SystemF.Claims.subst_var_flip.Bridge
import EtnaLean.SystemF.Claims.subst_var_flip.BugSoundness
import EtnaLean.SystemF.Lib.Preserve
/-!
# SystemF/subst_var_flip: fix soundness (FS) and its quantification

The mutation changes `subst` only, and the checker never calls `subst`:

* **FS-checker: PROVED for every input** (`Bridge.getTyp_eq`). Trivial; no evidence about b.
* **FS-step: REFUTED**: `fsStepWitness = λx:Top. λy:Top. (λz:Top. y) y` is valid, not a member, and
  the buggy step gives `λx. λy. x` (the redex body's free `y`, `Var 1`, is not decremented, so it
  now names `x`) where the base step gives `λx. λy. y`. `P` still holds on it (both binders have
  type `Top`): a collateral change.

Quantification (`Sb x = Sf x` is `Sb.pstep x.t = Sf.pstep x.t`, the checkers being equal):

* **Factoring**: `P` and `Pf` apply the same verdict (`SpecLib.mtypeCheck`, the base checker) to the
  same input type, so they differ only through the step (`P_iff_verdict`, `Pf_iff_verdict`); there
  are no reduct-side checker differences.
* **b ⊆ ¬r** for the step footprint `r x := Sb.pstep x.t = Sf.pstep x.t`: on a valid member the
  steps differ (`member_step_differs`; the buggy reduct has a free variable, the base reduct is
  typed by `Lib.pstep_preserves_mod_fuel`).
* **¬r ∖ b** has both kinds of input: collateral (`fsStepWitness`, `P` holds) and predicate
  incompleteness (`gapWitness`, from the blind author's gap (1): `P` fails, not a member).
* **A sufficient control-flow footprint** `Agree` (replays the base step on redex bodies):
  `Agree t → Sb.pstep t = Sf.pstep t` (`pstep_eq_of_agree`). It is not exact:
  `compensationWitness` has `Agree` false and equal steps (two wrong renumberings cancel).
  No clean exact footprint is claimed.
-/

namespace SystemF.Claims.subst_var_flip
open SystemF Typ Term Env

namespace FS

/-! ## FS-checker (trivial) -/

theorem fs_checker (x : Input) :
    Sb_subst_var_flip.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t := by
  rw [Bridge.getTyp_eq]

/-! ## FS-step: the witness -/

/-- `λx:Top. λy:Top. (λz:Top. y) y`. -/
def fsStepWitness : Input := ⟨Abs Top (Abs Top (App (Abs Top (Var 1)) (Var 0)))⟩

theorem fsStepWitness_valid : Valid fsStepWitness := by unfold Valid; decide

theorem fsStepWitness_not_member : member fsStepWitness = false := by decide

theorem fsStepWitness_steps :
    Sb_subst_var_flip.pstep fsStepWitness.t = some (Abs Top (Abs Top (Var 1))) ∧
      Sf.pstep fsStepWitness.t = some (Abs Top (Abs Top (Var 0))) := by decide

theorem fsStepWitness_step_differs :
    Sb_subst_var_flip.pstep fsStepWitness.t ≠ Sf.pstep fsStepWitness.t := by decide

/-- The change is harmless for `P` here. -/
theorem fsStepWitness_P : SpecSb_subst_var_flip.prop_SinglePreserve fsStepWitness.t = some true := by
  decide

/-! ## Factoring: `P` and `Pf` share the checker -/

theorem P_iff_verdict (x : Input) :
    P x ↔ Etna.Holds ((Sf.getTyp 40 .Empty x.t).map
      (SpecLib.mtypeCheck (Sb_subst_var_flip.pstep x.t))) := by
  unfold P SpecSb_subst_var_flip.prop_SinglePreserve
  rw [Bridge.getTyp_eq]
  have hm : SpecLibSb_subst_var_flip.mtypeCheck = SpecLib.mtypeCheck := by
    funext o T
    cases o <;> simp [SpecLibSb_subst_var_flip.mtypeCheck, SpecLib.mtypeCheck, Bridge.typeCheck_eq]
  rw [hm]
  cases Sf.getTyp 40 .Empty x.t <;> rfl

theorem Pf_iff_verdict (x : Input) :
    Pf x ↔ Etna.Holds ((Sf.getTyp 40 .Empty x.t).map (SpecLib.mtypeCheck (Sf.pstep x.t))) := by
  unfold Pf SpecSf.prop_SinglePreserve
  cases Sf.getTyp 40 .Empty x.t <;> rfl

/-! ## b ⊆ ¬r -/

/-- On a valid member the buggy and base steps differ. -/
theorem member_step_differs (x : Input) (hv : Valid x) (hm : member x = true) :
    Sb_subst_var_flip.pstep x.t ≠ Sf.pstep x.t := by
  obtain ⟨ty, t', hty, hs, hf⟩ := BS.member_reduct x hv hm
  intro heq
  rw [hs] at heq
  rw [Bridge.getTyp_eq] at hty
  obtain ⟨N, hN⟩ := Lib.pstep_preserves_mod_fuel 40 x.t t' ty hty heq.symm
  have h := hN N (Nat.le_refl _)
  have hnone := BS.getTyp_none_of_hasFree N t' .Empty 0 hf (Nat.zero_le _)
  rw [Bridge.getTyp_eq] at hnone
  simp [Lib.typeCheckN, hnone] at h

/-! ## ¬r ∖ b: predicate incompleteness -/

/-- `λx:Top. λy:(∀X<:Top. X). (λz:Top. y) y` (the blind author's first gap example), of type
`Top → (∀X<:Top. X) → ∀X<:Top. X`. The buggy reduct `λx. λy. x` is closed but has type
`Top → (∀X<:Top. X) → Top`, not a subtype; the base reduct `λx. λy. y` keeps the type. -/
def gapWitness : Input := ⟨Abs Top (Abs (All Top (TVar 0)) (App (Abs Top (Var 1)) (Var 0)))⟩

theorem gapWitness_valid : Valid gapWitness := by unfold Valid; decide

theorem gapWitness_not_member : member gapWitness = false := by decide

theorem gapWitness_P : SpecSb_subst_var_flip.prop_SinglePreserve gapWitness.t = some false := by
  decide

theorem gapWitness_Pf : SpecSf.prop_SinglePreserve gapWitness.t = some true := by decide

/-! ## A sufficient control-flow footprint -/

/-- The buggy and base `subst u x s` agree on `Var y` at cutoff `c` (`x` plus the λs above) iff
`y = c` (both substitute) or `y = 0` (`0 - 1 = 0`). -/
def substSame (x : Nat) : Term → Bool
  | Var y => y == x || y == 0
  | Abs _ b => substSame (x + 1) b
  | App f a => substSame x f && substSame x a
  | TAbs _ b => substSame x b
  | TApp f _ => substSame x f

theorem subst_eq_of_substSame :
    ∀ (u : Term) (x : Nat) (s : Term), substSame x u = true →
      Sb_subst_var_flip.subst u x s = Sf.subst u x s
  | Var y, x, s, h => by
    simp only [substSame, Bool.or_eq_true, beq_iff_eq] at h
    simp only [Sb_subst_var_flip.subst, Impl.subst]
    rcases h with rfl | rfl
    · simp
    · by_cases hx : 0 < x <;> simp [hx] <;> omega
  | Abs T b, x, s, h => by
    simp only [Sb_subst_var_flip.subst, Impl.subst, Bridge.shift_eq]
    rw [subst_eq_of_substSame b (1 + x) _ (by rw [Nat.add_comm]; exact h)]
  | App f a, x, s, h => by
    simp only [substSame, Bool.and_eq_true] at h
    simp only [Sb_subst_var_flip.subst, Impl.subst, subst_eq_of_substSame f x s h.1,
      subst_eq_of_substSame a x s h.2]
  | TAbs T b, x, s, h => by
    simp only [Sb_subst_var_flip.subst, Impl.subst, Bridge.shiftTyp_eq]
    rw [subst_eq_of_substSame b x _ h]
  | TApp f T, x, s, h => by
    simp only [Sb_subst_var_flip.subst, Impl.subst, subst_eq_of_substSame f x s h]

/-- Every β-redex the step contracts substitutes into a (base-stepped) body on which the buggy and
base `subst` agree. A control-flow footprint: it replays the base step on redex bodies. -/
def Agree : Term → Bool
  | Var _ => true
  | Abs _ b => Agree b
  | App (Abs _ b) a => Agree b && Agree a && substSame 0 (Impl.fromMaybe b (Impl.pstep b))
  | App f a => Agree f && Agree a
  | TAbs _ b => Agree b
  | TApp f _ => Agree f

theorem agree_app {f : Term} (hf : ∀ T b, f ≠ Abs T b) (a : Term) :
    Agree (App f a) = (Agree f && Agree a) := by
  cases f with
  | Abs T b => exact absurd rfl (hf T b)
  | _ => rfl

theorem agree_tapp (f : Term) (U : Typ) : Agree (TApp f U) = Agree f := by
  cases f <;> rfl

theorem fromMaybe_eq (t : Term) (o : Option Term) :
    Sb_subst_var_flip.fromMaybe t o = Impl.fromMaybe t o := by
  cases o <;> rfl

theorem pstep_eq_of_agree : ∀ (t : Term), Agree t = true →
    Sb_subst_var_flip.pstep t = Sf.pstep t
  | Var y, _ => rfl
  | Abs T b, h => by
    simp only [Sb_subst_var_flip.pstep, Impl.pstep, pstep_eq_of_agree b h]
  | App (Abs T b) a, h => by
    simp only [Agree, Bool.and_eq_true] at h
    obtain ⟨⟨hb, ha⟩, hs⟩ := h
    simp only [Sb_subst_var_flip.pstep, Impl.pstep, pstep_eq_of_agree b hb, pstep_eq_of_agree a ha,
      fromMaybe_eq]
    rw [subst_eq_of_substSame _ 0 _ hs]
  | App (Var y) a, h | App (App f1 f2) a, h | App (TAbs T f1) a, h | App (TApp f1 T) a, h => by
    rw [agree_app (by simp), Bool.and_eq_true] at h
    rw [Sb_subst_var_flip.pstep.eq_3 _ a (by simp), Impl.pstep.eq_3 _ a (by simp),
      pstep_eq_of_agree _ h.1, pstep_eq_of_agree a h.2]
    cases Impl.pstep _ <;> cases Impl.pstep a <;> rfl
  | TAbs T b, h => by
    simp only [Sb_subst_var_flip.pstep, Impl.pstep, pstep_eq_of_agree b h]
  | TApp (TAbs T b) U, h => by
    simp only [Sb_subst_var_flip.pstep, Impl.pstep, pstep_eq_of_agree b h, fromMaybe_eq,
      Bridge.substTyp_eq]
  | TApp (Var y) U, h | TApp (Abs T f1) U, h | TApp (App f1 f2) U, h | TApp (TApp f1 T) U, h => by
    rw [agree_tapp] at h
    rw [Sb_subst_var_flip.pstep.eq_6 _ U (by simp), Impl.pstep.eq_6 _ U (by simp),
      pstep_eq_of_agree _ h]

/-- `Agree` is not exact: `λx:Top. λy:Top. (λa:Top. (λb:Top. a) y) x`. The buggy step leaves the
inner `a` as `Var 1` instead of `Var 0` and then keeps it (`1 > 0`) instead of substituting `x`;
both end at `λx. λy. x`. -/
def compensationWitness : Input :=
  ⟨Abs Top (Abs Top (App (Abs Top (App (Abs Top (Var 1)) (Var 1))) (Var 1)))⟩

theorem compensationWitness_valid : Valid compensationWitness := by unfold Valid; decide

theorem compensationWitness_not_member : member compensationWitness = false := by decide

theorem compensationWitness_not_agree : Agree compensationWitness.t = false := by decide

theorem compensationWitness_steps_equal :
    Sb_subst_var_flip.pstep compensationWitness.t = Sf.pstep compensationWitness.t := by decide

end FS

open FS in
/-- **FS-step: REFUTED.** -/
theorem fix_soundness_step_refuted :
    ∃ x, Valid x ∧ member x = false ∧ Sb_subst_var_flip.pstep x.t ≠ Sf.pstep x.t :=
  ⟨fsStepWitness, fsStepWitness_valid, fsStepWitness_not_member, fsStepWitness_step_differs⟩

/-- **FS-checker: PROVED** (for every input: the checker does not call `subst`). -/
theorem fix_soundness_checker (x : Input) (_hv : Valid x) (_hm : member x = false) :
    Sb_subst_var_flip.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  FS.fs_checker x

/-- **FS (conjunction): REFUTED** by the FS-step witness. -/
theorem fix_soundness_refuted :
    ¬ ∀ x, Valid x → member x = false →
      Sb_subst_var_flip.pstep x.t = Sf.pstep x.t ∧
        Sb_subst_var_flip.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t := fun h =>
  FS.fsStepWitness_step_differs (h _ FS.fsStepWitness_valid FS.fsStepWitness_not_member).1

end SystemF.Claims.subst_var_flip
