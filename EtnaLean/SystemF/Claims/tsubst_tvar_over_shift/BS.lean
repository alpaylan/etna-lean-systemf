import EtnaLean.SystemF.Claims.tsubst_tvar_over_shift.Exact
import EtnaLean.SystemF.Claims.tsubst_tvar_over_shift.Family2
/-!
# SystemF/tsubst_tvar_over_shift: bug soundness (BS)

`∀ x, Valid x → member x = true → ¬ P x`, over the buggy code `SystemF.Sb_tsubst_tvar_over_shift`
(its step and its checker).

A member is a chain of `Abs`/`TAbs` binders around a type redex `TApp (TAbs B body) A` with a
redex-free body, so the step contracts exactly that redex (`pstep_redexFree`). The binders are
carried through by `prefix_breaks` (the input's and the reduct's types share the binders, and
subtyping between them inverts to subtyping between the redex's and the reduct's types). At the
redex:

* family 1 (`family1`): the buggy checker types the input at `Sb.tsubst U 0 A` (`U` the body's type).
  The reduct is the base substitution of the body (`substTyp_clean`) and has no `TApp`, so the buggy
  checker is the base checker on it (`getTyp_noTApp`), and it types it at exactly
  `Impl.tsubst U 0 A` (`typed_substB_exact`, `typed_det`). The witnessed inner reference makes
  that type not a subtype of the input's (`not_sub_witnessed`);
* family 2 (`typeArgBreaks_none`): the buggy checker rejects the reduct.

Either way the reduct's `typeCheck` is `false`.
-/

namespace SystemF.Claims.tsubst_tvar_over_shift
open SystemF Typ Term Env

/-! ## The buggy checker on binders and on the redex -/

theorem getTyp_abs_some {n : Nat} {e : Env} {D : Typ} {t : Term} {T : Typ}
    (h : Sb_tsubst_tvar_over_shift.getTyp n e (Abs D t) = some T) :
    ∃ T2, Sb_tsubst_tvar_over_shift.getTyp n (EVar e D) t = some T2 ∧ T = Arr D T2 := by
  simp only [Sb_tsubst_tvar_over_shift.getTyp] at h
  split at h
  · rename_i T2 h2; simp only [Option.some.injEq] at h; exact ⟨T2, h2, h.symm⟩
  · simp at h

theorem getTyp_tabs_some {n : Nat} {e : Env} {D : Typ} {t : Term} {T : Typ}
    (h : Sb_tsubst_tvar_over_shift.getTyp n e (TAbs D t) = some T) :
    ∃ T2, Sb_tsubst_tvar_over_shift.getTyp n (EBound e D) t = some T2 ∧ T = All D T2 := by
  simp only [Sb_tsubst_tvar_over_shift.getTyp] at h
  split at h
  · rename_i T2 h2; simp only [Option.some.injEq] at h; exact ⟨T2, h2, h.symm⟩
  · simp at h

/-- The buggy checker types a type redex at the buggy instantiation of the body's type. -/
theorem getTyp_redex {n : Nat} {e : Env} {B A Tin : Typ} {body : Term}
    (h : Sb_tsubst_tvar_over_shift.getTyp n e (TApp (TAbs B body) A) = some Tin) :
    ∃ U, Sb_tsubst_tvar_over_shift.getTyp n (EBound e B) body = some U ∧
      Impl.subCheck n e A B = true ∧ Tin = Sb_tsubst_tvar_over_shift.tsubst U 0 A := by
  obtain ⟨ty1, a, b, h1, hp, hs, rfl⟩ := getTyp_tapp_some h
  obtain ⟨U, hU, rfl⟩ := getTyp_tabs_some h1
  obtain ⟨ha, hb⟩ : a = B ∧ b = U := by
    simpa using Lib.Promote.all_eq (Lib.promote_of_promoteTVar hp)
  exact ⟨U, hU, ha ▸ hs, by rw [hb]⟩

/-! ## Family 1 -/

theorem family1 {e : Env} {B A Tin T' : Typ} {body : Term}
    (hm : instantiationBreaks e B body A = true)
    (hin : Sb_tsubst_tvar_over_shift.getTyp 40 e (TApp (TAbs B body) A) = some Tin)
    (hred : Sb_tsubst_tvar_over_shift.getTyp 1000 e
      (Sb_tsubst_tvar_over_shift.substTyp body 0 A) = some T')
    (E : Env) : ¬ Lib.Sub E T' Tin := by
  simp only [instantiationBreaks, Bool.and_eq_true] at hm
  obtain ⟨⟨⟨⟨_, hnt⟩, hcl⟩, hsafe⟩, hU⟩ := hm
  obtain ⟨U, hU', hAB, rfl⟩ := getTyp_redex hin
  rw [hU'] at hU
  rw [getTyp_noTApp hnt] at hU'
  have hs : Lib.SubstB 0 A (EBound e B) e := Lib.SubstB.here (Lib.sub_of_subCheck hAB)
  have hmode : Mode1 body (EBound e B) 0 A := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hsafe
    rcases hsafe with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, EnvAvoids.init e B⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨Impl.tshift 0 B, rfl, noArrowBound_tshift h 0⟩))
    · subst h
      exact Or.inr (Or.inr (Or.inr ⟨Impl.tshift 0 A, rfl, Lib.tsubst_tshift_cancel A 0 A⟩))
  have hexact := typed_substB_exact (Lib.typed_of_getTyp hU') hnt hs hmode
  rw [substTyp_clean A hcl hnt, getTyp_noTApp (by rw [noTApp_substTyp]; exact hnt)] at hred
  rw [typed_det (Lib.typed_of_getTyp hred) hexact]
  exact (not_sub_witnessed U true [] E A hU (BoundsShape.nil E)).1 rfl

/-! ## The binder prefix -/

/-- A member steps, and no type the buggy checker gives the reduct is a subtype of the input's
type, in any environment. -/
theorem prefix_breaks (t : Term) : ∀ (e : Env) (Tin : Typ), redexUnderBinders e t = true →
    Sb_tsubst_tvar_over_shift.getTyp 40 e t = some Tin →
    ∃ t', Sb_tsubst_tvar_over_shift.pstep t = some t' ∧
      ∀ T', Sb_tsubst_tvar_over_shift.getTyp 1000 e t' = some T' → ∀ E, ¬ Lib.Sub E T' Tin := by
  induction t with
  | Var _ => intro e Tin h; simp [redexUnderBinders] at h
  | App _ _ _ _ => intro e Tin h; simp [redexUnderBinders] at h
  | Abs D t ih =>
    intro e Tin hm hin
    simp only [redexUnderBinders] at hm
    obtain ⟨Tin0, hin0, rfl⟩ := getTyp_abs_some hin
    obtain ⟨t', hst, hno⟩ := ih (EVar e D) Tin0 hm hin0
    refine ⟨Abs D t', by rw [Sb_tsubst_tvar_over_shift.pstep.eq_1, hst]; rfl, ?_⟩
    intro T' hT' E hsub
    obtain ⟨T0, hT0, rfl⟩ := getTyp_abs_some hT'
    exact hno T0 hT0 E (Lib.Sub.arr_arr_inv hsub).2
  | TAbs D t ih =>
    intro e Tin hm hin
    simp only [redexUnderBinders] at hm
    obtain ⟨Tin0, hin0, rfl⟩ := getTyp_tabs_some hin
    obtain ⟨t', hst, hno⟩ := ih (EBound e D) Tin0 hm hin0
    refine ⟨TAbs D t', by rw [Sb_tsubst_tvar_over_shift.pstep.eq_4, hst]; rfl, ?_⟩
    intro T' hT' E hsub
    obtain ⟨T0, hT0, rfl⟩ := getTyp_tabs_some hT'
    exact hno T0 hT0 (EBound E D) (Lib.Sub.all_all_inv hsub).2
  | TApp f A _ =>
    intro e Tin hm hin
    cases f with
    | TAbs B body =>
      simp only [redexUnderBinders, Bool.or_eq_true] at hm
      have hrf : redexFree body = true := by
        rcases hm with h | h
        · simp only [instantiationBreaks, Bool.and_eq_true] at h; exact h.1.1.1.1
        · simp only [typeArgBreaks, Bool.and_eq_true] at h; exact h.1
      refine ⟨Sb_tsubst_tvar_over_shift.substTyp body 0 A, ?_, ?_⟩
      · rw [Sb_tsubst_tvar_over_shift.pstep.eq_5, pstep_redexFree hrf]; rfl
      · intro T' hT' E
        rcases hm with h | h
        · exact family1 h hin hT' E
        · rw [typeArgBreaks_none A h 1000] at hT'; cases hT'
    | _ => simp [redexUnderBinders] at hm

/-! ## Bug soundness -/

theorem bs : ∀ x, Valid x → member x = true → ¬ P x := by
  intro ⟨t⟩ hv hm hp
  simp only [Valid] at hv
  simp only [member] at hm
  obtain ⟨Tin, hTin⟩ := Option.isSome_iff_exists.1 hv
  obtain ⟨t', hst, hno⟩ := prefix_breaks t .Empty Tin hm hTin
  simp only [P, Etna.Holds, SpecSb_tsubst_tvar_over_shift.prop_SinglePreserve, hTin, hst,
    SpecLibSb_tsubst_tvar_over_shift.mtypeCheck, Sb_tsubst_tvar_over_shift.typeCheck] at hp
  split at hp
  · rename_i T' hT'
    rw [Bridge.subCheck_eq] at hp
    cases hc : Impl.subCheck 1000 .Empty T' Tin with
    | false => rw [hc] at hp; exact hp rfl
    | true => exact hno T' hT' .Empty (Lib.sub_of_subCheck hc)
  · exact hp rfl

end SystemF.Claims.tsubst_tvar_over_shift
