import EtnaLean.SystemF.Claims.tsubst_tvar_over_shift.Agree
/-!
# SystemF/tsubst_tvar_over_shift: fix soundness (FS) and its quantification

FS over the pair (step, checker's verdict on the input):
`Valid x → member x = false → Sb.pstep x.t = Sf.pstep x.t ∧ Sb.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t`.

* **Refuted, both conjuncts** (`decide`). `fsWitness = (ΛX. λx:∀A.∀B.A. x) [Top]` (4 nodes, the
  smallest shape with a type redex): its annotation has an inner reference (`A` is `TVar 1` under
  two `∀`s), which the buggy `tsubst` renames to `B` in the reduct and in the input's type alike.
  It is not a member (the annotation is not clean) and P holds on it (collateral change).
  `fsCheckerOnly = λf:(∀X.∀A.∀B.A). f [Top]` (3 nodes, no redex) changes only the checker.
* **Footprint** r = `noTApp x.t` (a pure input condition): under r the pair is unchanged
  (`fs_of_noTApp`) and so is `prop_SinglePreserve`, including the reduct's check by the variant's
  own checker (`prop_eq_of_noTApp`, `P_iff_Pf_of_noTApp`). b ⊆ ¬r (`member_hasTApp`). r is not
  exact (`noTApp_not_exact`); `¬r ∖ b` has collateral changes (`fsWitness`), predicate
  incompleteness (`missWitness`, a valid non-member with ¬P), agreement (`noTApp_not_exact`), and
  a reduct-side checker difference that the verdict masks (`reductCheckerDiff`).
-/

namespace SystemF.Claims.tsubst_tvar_over_shift
open SystemF Typ Term Env

/-! ## Refutation -/

/-- `(ΛX. λx:(∀A.∀B.A). x) [Top]`. -/
def fsWitness : Term := TApp (TAbs Top (Abs (All Top (All Top (TVar 1))) (Var 0))) Top

theorem fs_step_refuted : Valid ⟨fsWitness⟩ ∧ member ⟨fsWitness⟩ = false ∧
    Sb_tsubst_tvar_over_shift.pstep fsWitness ≠ Sf.pstep fsWitness := by
  unfold Valid; decide

theorem fs_checker_refuted : Valid ⟨fsWitness⟩ ∧ member ⟨fsWitness⟩ = false ∧
    Sb_tsubst_tvar_over_shift.getTyp 40 .Empty fsWitness ≠ Sf.getTyp 40 .Empty fsWitness := by
  unfold Valid; decide

theorem fs_refuted : ∃ x : Input, Valid x ∧ member x = false ∧
    ¬ (Sb_tsubst_tvar_over_shift.pstep x.t = Sf.pstep x.t ∧
      Sb_tsubst_tvar_over_shift.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t) :=
  ⟨⟨fsWitness⟩, fs_step_refuted.1, fs_step_refuted.2.1, fun h => fs_step_refuted.2.2 h.1⟩

/-- Collateral change: on `fsWitness` the step and the checker err consistently, and P holds. -/
theorem fsWitness_P : P ⟨fsWitness⟩ := by
  unfold P Etna.Holds; decide

/-- `λf:(∀X.∀A.∀B.A). f [Top]`: no redex, so the step agrees; the checker does not. -/
def fsCheckerOnly : Term := Abs (All Top (All Top (All Top (TVar 1)))) (TApp (Var 0) Top)

theorem fsCheckerOnly_facts : Valid ⟨fsCheckerOnly⟩ ∧ member ⟨fsCheckerOnly⟩ = false ∧
    Sb_tsubst_tvar_over_shift.pstep fsCheckerOnly = Sf.pstep fsCheckerOnly ∧
    Sb_tsubst_tvar_over_shift.getTyp 40 .Empty fsCheckerOnly ≠ Sf.getTyp 40 .Empty fsCheckerOnly := by
  unfold Valid; decide

/-! ## The footprint `noTApp` -/

theorem noTApp_shift (x : Int) (t : Term) : noTApp (Impl.shift x t) = noTApp t := by
  induction t generalizing x with
  | Var y => simp only [Impl.shift]; split <;> rfl
  | _ => simp_all [Impl.shift, noTApp]

theorem noTApp_shiftTyp (x : Nat) (t : Term) : noTApp (Impl.shiftTyp x t) = noTApp t := by
  induction t generalizing x <;> simp_all [Impl.shiftTyp, noTApp]

theorem noTApp_subst {t s : Term} (x : Nat) (ht : noTApp t = true) (hs : noTApp s = true) :
    noTApp (Impl.subst t x s) = true := by
  induction t generalizing x s with
  | Var y =>
    simp only [Impl.subst]
    split
    · rfl
    · split
      · exact hs
      · rfl
  | Abs D b ih =>
    simp only [noTApp] at ht
    simp only [Impl.subst, noTApp]
    exact ih _ ht (by rw [noTApp_shift]; exact hs)
  | App f a ihf iha =>
    simp only [noTApp, Bool.and_eq_true] at ht
    simp only [Impl.subst, noTApp, Bool.and_eq_true]
    exact ⟨ihf x ht.1 hs, iha x ht.2 hs⟩
  | TAbs D b ih =>
    simp only [noTApp] at ht
    simp only [Impl.subst, noTApp]
    exact ih x ht (by rw [noTApp_shiftTyp]; exact hs)
  | TApp _ _ _ => simp [noTApp] at ht

theorem noTApp_fromMaybe {t : Term} (ht : noTApp t = true)
    (h : ∀ t', Impl.pstep t = some t' → noTApp t' = true) :
    noTApp (Impl.fromMaybe t (Impl.pstep t)) = true := by
  cases hp : Impl.pstep t with
  | none => exact ht
  | some t' => exact h t' hp

/-- What `pstep_noTApp` says about a term. -/
def StepAgrees (t : Term) : Prop :=
  Sb_tsubst_tvar_over_shift.pstep t = Impl.pstep t ∧ ∀ t', Impl.pstep t = some t' → noTApp t' = true

/-- An application whose head is not an abstraction. -/
theorem stepAgrees_app {f a : Term} (hf : ∀ D b, f ≠ Abs D b) (hna : noTApp f = true ∧ noTApp a = true)
    (ihf : StepAgrees f) (iha : StepAgrees a) : StepAgrees (App f a) := by
  refine ⟨?_, ?_⟩
  · rw [Sb_tsubst_tvar_over_shift.pstep.eq_3 _ _ (fun D b hfb => hf D b hfb),
      Impl.pstep.eq_3 _ _ (fun D b hfb => hf D b hfb), ihf.1, iha.1]
    cases Impl.pstep f <;> cases Impl.pstep a <;> rfl
  · intro t' hp
    rw [Lib.pstep_app_some hf hp]
    simp only [noTApp, Bool.and_eq_true]
    exact ⟨noTApp_fromMaybe hna.1 ihf.2, noTApp_fromMaybe hna.2 iha.2⟩

/-- On a term with no `TApp`, the buggy step is the base step, and the reduct has no `TApp`. -/
theorem pstep_noTApp : (t : Term) → noTApp t = true → StepAgrees t
  | Var _, _ => ⟨rfl, fun _ h => by simp [Impl.pstep] at h⟩
  | Abs D b, h => by
    have ih := pstep_noTApp b (by simpa [noTApp] using h)
    refine ⟨by rw [Sb_tsubst_tvar_over_shift.pstep.eq_1, Impl.pstep.eq_1, ih.1], ?_⟩
    intro t' hp
    obtain ⟨b', hb', rfl⟩ := Lib.pstep_abs_some hp
    simpa [noTApp] using ih.2 b' hb'
  | TAbs D b, h => by
    have ih := pstep_noTApp b (by simpa [noTApp] using h)
    refine ⟨by rw [Sb_tsubst_tvar_over_shift.pstep.eq_4, Impl.pstep.eq_4, ih.1], ?_⟩
    intro t' hp
    obtain ⟨b', hb', rfl⟩ := Lib.pstep_tabs_some hp
    simpa [noTApp] using ih.2 b' hb'
  | App (Abs D b) a, h => by
    simp only [noTApp, Bool.and_eq_true] at h
    have ihb := pstep_noTApp b h.1
    have iha := pstep_noTApp a h.2
    refine ⟨?_, ?_⟩
    · rw [Sb_tsubst_tvar_over_shift.pstep.eq_2, Impl.pstep.eq_2, ihb.1, iha.1, Bridge.subst_eq,
        Bridge.fromMaybe_eq]
    · intro t' hp
      rw [Impl.pstep.eq_2] at hp
      cases hp
      exact noTApp_subst 0 (noTApp_fromMaybe h.1 ihb.2) (noTApp_fromMaybe h.2 iha.2)
  | App (Var y) a, h => by
    have hna : noTApp (Var y) = true ∧ noTApp a = true := by simpa [noTApp] using h
    exact stepAgrees_app (by simp) hna (pstep_noTApp _ hna.1) (pstep_noTApp a hna.2)
  | App (App f1 f2) a, h => by
    have hna : noTApp (App f1 f2) = true ∧ noTApp a = true := by
      simp only [noTApp, Bool.and_eq_true] at h ⊢; exact ⟨h.1, h.2⟩
    exact stepAgrees_app (by simp) hna (pstep_noTApp _ hna.1) (pstep_noTApp a hna.2)
  | App (TAbs D b) a, h => by
    have hna : noTApp (TAbs D b) = true ∧ noTApp a = true := by
      simp only [noTApp, Bool.and_eq_true] at h ⊢; exact ⟨h.1, h.2⟩
    exact stepAgrees_app (by simp) hna (pstep_noTApp _ hna.1) (pstep_noTApp a hna.2)
  | App (TApp f T) a, h => by simp [noTApp] at h
  | TApp _ _, h => by simp [noTApp] at h

/-- Under r the pair is unchanged (no `Valid` needed). -/
theorem fs_of_noTApp (x : Input) (h : noTApp x.t = true) :
    Sb_tsubst_tvar_over_shift.pstep x.t = Sf.pstep x.t ∧
      Sb_tsubst_tvar_over_shift.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  ⟨(pstep_noTApp x.t h).1, getTyp_noTApp h⟩

/-- Factoring: under r the property itself is unchanged, including the reduct's check by each
variant's own checker. -/
theorem prop_eq_of_noTApp (t : Term) (h : noTApp t = true) :
    SpecSb_tsubst_tvar_over_shift.prop_SinglePreserve t = SpecSf.prop_SinglePreserve t := by
  simp only [SpecSb_tsubst_tvar_over_shift.prop_SinglePreserve, SpecSf.prop_SinglePreserve,
    Spec.prop_SinglePreserve, getTyp_noTApp h, (pstep_noTApp t h).1]
  cases Impl.getTyp 40 .Empty t with
  | none => rfl
  | some ty =>
    cases hp : Impl.pstep t with
    | none => rfl
    | some t' =>
      have ht' := (pstep_noTApp t h).2 t' hp
      simp only [SpecLibSb_tsubst_tvar_over_shift.mtypeCheck, SpecLib.mtypeCheck,
        Sb_tsubst_tvar_over_shift.typeCheck, Impl.typeCheck, getTyp_noTApp ht', Bridge.subCheck_eq]
      cases Impl.getTyp 1000 .Empty t' <;> rfl

theorem P_iff_Pf_of_noTApp (x : Input) (h : noTApp x.t = true) : P x ↔ Pf x := by
  unfold P Pf
  rw [prop_eq_of_noTApp x.t h]

/-- b ⊆ ¬r: every member has a type redex. -/
theorem member_hasTApp (x : Input) (h : member x = true) : noTApp x.t = false := by
  suffices ∀ (t : Term) (e : Env), redexUnderBinders e t = true → noTApp t = false from
    this x.t .Empty h
  intro t
  induction t with
  | Abs D b ih => intro e h; simp only [redexUnderBinders] at h; simpa [noTApp] using ih _ h
  | TAbs D b ih => intro e h; simp only [redexUnderBinders] at h; simpa [noTApp] using ih _ h
  | TApp _ _ _ => intro _ _; rfl
  | _ => intro e h; simp [redexUnderBinders] at h

/-- r is not exact: `(ΛX. λx:X. x) [Top]` has a `TApp`, yet the pair is unchanged. -/
def agreeWitness : Term := TApp (TAbs Top (Abs (TVar 0) (Var 0))) Top

theorem noTApp_not_exact : Valid ⟨agreeWitness⟩ ∧ noTApp agreeWitness = false ∧
    Sb_tsubst_tvar_over_shift.pstep agreeWitness = Sf.pstep agreeWitness ∧
    Sb_tsubst_tvar_over_shift.getTyp 40 .Empty agreeWitness = Sf.getTyp 40 .Empty agreeWitness := by
  unfold Valid; decide

/-- Predicate incompleteness: the blind report's shortest miss of group (a),
`((Λ<:T.(Λ<:0.(λ:(∀<:1.1).(Λ<:(1->0).x0)))) [T])` in its notation, i.e.
`(ΛX. ΛY<:X. λx:(∀A<:X. Y). ΛZ<:(X→Y). x) [Top]`: valid, not a member, and ¬P. -/
def missWitness : Term :=
  TApp (TAbs Top (TAbs (TVar 0) (Abs (All (TVar 1) (TVar 1)) (TAbs (Arr (TVar 1) (TVar 0)) (Var 0)))))
    Top

theorem missWitness_facts : Valid ⟨missWitness⟩ ∧ member ⟨missWitness⟩ = false ∧ ¬ P ⟨missWitness⟩ := by
  unfold Valid P Etna.Holds; decide

/-- A reduct-side checker difference masked by the verdict:
`(λg:Top. g) (λf:(∀X.∀A.∀B.A). f [Top])`. The input pair is unchanged (its type is `Top`), the
step is the same, but on the common reduct the two checkers give different types; both verdicts
are `true`. -/
def reductCheckerDiff : Term := App (Abs Top (Var 0)) fsCheckerOnly

theorem reductCheckerDiff_facts : Valid ⟨reductCheckerDiff⟩ ∧ member ⟨reductCheckerDiff⟩ = false ∧
    Sb_tsubst_tvar_over_shift.pstep reductCheckerDiff = some fsCheckerOnly ∧
    Sf.pstep reductCheckerDiff = some fsCheckerOnly ∧
    Sb_tsubst_tvar_over_shift.getTyp 40 .Empty reductCheckerDiff =
      Sf.getTyp 40 .Empty reductCheckerDiff ∧
    Sb_tsubst_tvar_over_shift.getTyp 1000 .Empty fsCheckerOnly ≠ Sf.getTyp 1000 .Empty fsCheckerOnly ∧
    P ⟨reductCheckerDiff⟩ ∧ Pf ⟨reductCheckerDiff⟩ := by
  unfold Valid P Pf Etna.Holds; decide

end SystemF.Claims.tsubst_tvar_over_shift
