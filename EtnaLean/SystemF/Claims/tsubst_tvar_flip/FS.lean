import EtnaLean.SystemF.Claims.tsubst_tvar_flip.BS
import EtnaLean.SystemF.Lib.Rel
/-!
# SystemF/tsubst_tvar_flip: fix soundness (FS) and its quantification

FS over the pair (step, checker's verdict on the input):
`Valid x → member x = false → Sb.pstep x.t = Sf.pstep x.t ∧ Sb.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t`.

The mutation is in `tsubst`, which both the step (`substTyp`, at a type-beta redex) and the
checker (`getTyp`'s `TApp` rule) call, so neither conjunct is trivial. Both are refuted
(`fs_step_refuted`, `fs_checker_refuted`; `fsCheckerOnly` refutes FS-checker on an input where
FS-step holds).

Quantification: `tsubst` is reached only through a `TApp` node, so a term with no `TApp`
(`noTApp`) gets the same step, the same input type, and (since its reduct has no `TApp` either)
the same reduct verdict from both codes: `fs_of_noTApp`, `prop_eq_of_noTApp` (P = Pf on such
inputs). This footprint is sound but not exact (`noTApp_not_exact`), and every member of b has a
`TApp` (`member_hasTApp`).
-/

namespace SystemF.Claims.tsubst_tvar_flip
open SystemF Typ Term Env

/-! ## FS refuted -/

/-- `ΛA.ΛB.(ΛY.λz:B.z)[Top]`: the type redex's body mentions an outer variable that is not the
outermost one, so neither clause of `member` fires; the buggy `tsubst` does not decrement it. -/
def fsWitness : Term := TAbs Top (TAbs Top (TApp (TAbs Top (Abs (TVar 1) (Var 0))) Top))

theorem fs_step_refuted :
    Valid ⟨fsWitness⟩ ∧ member ⟨fsWitness⟩ = false ∧
      Sb_tsubst_tvar_flip.pstep fsWitness ≠ Sf.pstep fsWitness := by
  unfold Valid; decide

theorem fs_checker_refuted :
    Valid ⟨fsWitness⟩ ∧ member ⟨fsWitness⟩ = false ∧
      Sb_tsubst_tvar_flip.getTyp 40 .Empty fsWitness ≠ Sf.getTyp 40 .Empty fsWitness := by
  unfold Valid; decide

/-- On `fsWitness` the buggy code errs consistently: P holds (a collateral change, not a missed
bug). -/
theorem fsWitness_P : P ⟨fsWitness⟩ := by
  unfold P Etna.Holds; decide

theorem fs_refuted : ∃ x, Valid x ∧ member x = false ∧
    ¬ (Sb_tsubst_tvar_flip.pstep x.t = Sf.pstep x.t ∧
      Sb_tsubst_tvar_flip.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t) :=
  ⟨⟨fsWitness⟩, fs_step_refuted.1, fs_step_refuted.2.1, fun h => fs_step_refuted.2.2 h.1⟩

/-- `ΛT.ΛT.λx:0.(ΛT.x)[0]`: the same step in both codes, a different input type (the buggy
checker reads `x`'s type `1` under the type redex as `1` after the instantiation instead of `0`),
and P fails (a missed bug of b: predicate incompleteness). -/
def fsCheckerOnly : Term := TAbs Top (TAbs Top (Abs (TVar 0) (TApp (TAbs Top (Var 0)) (TVar 0))))

theorem fsCheckerOnly_facts :
    Valid ⟨fsCheckerOnly⟩ ∧ member ⟨fsCheckerOnly⟩ = false ∧
      Sb_tsubst_tvar_flip.pstep fsCheckerOnly = Sf.pstep fsCheckerOnly ∧
      Sb_tsubst_tvar_flip.getTyp 40 .Empty fsCheckerOnly ≠ Sf.getTyp 40 .Empty fsCheckerOnly ∧
      ¬ P ⟨fsCheckerOnly⟩ := by
  unfold Valid P Etna.Holds; decide

/-! ## Footprint: terms without a type application -/

/-- The term has no `TApp` node. -/
def noTApp : Term → Bool
  | Var _ => true
  | Abs _ t => noTApp t
  | App t1 t2 => noTApp t1 && noTApp t2
  | TAbs _ t => noTApp t
  | TApp _ _ => false

theorem getTyp_eq_of_noTApp {f : Nat} {e : Env} {t : Term} (h : noTApp t = true) :
    Sb_tsubst_tvar_flip.getTyp f e t = Impl.getTyp f e t := by
  induction t generalizing e with
  | Var x => simp only [Sb_tsubst_tvar_flip.getTyp, Impl.getTyp, Bridge.wfEnv_eq, Bridge.getVar_eq]
  | Abs ty t ih =>
    simp only [noTApp] at h
    simp only [Sb_tsubst_tvar_flip.getTyp, Impl.getTyp, ih h]
    cases Impl.getTyp f (EVar e ty) t <;> rfl
  | TAbs ty t ih =>
    simp only [noTApp] at h
    simp only [Sb_tsubst_tvar_flip.getTyp, Impl.getTyp, ih h]
    cases Impl.getTyp f (EBound e ty) t <;> rfl
  | App t1 t2 ih1 ih2 =>
    simp only [noTApp, Bool.and_eq_true] at h
    simp only [Sb_tsubst_tvar_flip.getTyp, Impl.getTyp, ih1 h.1, ih2 h.2, Bridge.promoteTVar_eq,
      Bridge.subCheck_eq]
    cases Impl.getTyp f e t1 with
    | none => rfl
    | some T1 =>
      simp only
      cases Impl.promoteTVar f e T1 with
      | none => rfl
      | some P =>
        cases P <;> first | rfl | (cases Impl.getTyp f e t2 <;> rfl)
  | TApp _ _ _ => simp [noTApp] at h

theorem pstep_eq_of_noTApp {t : Term} (h : noTApp t = true) :
    Sb_tsubst_tvar_flip.pstep t = Impl.pstep t := by
  induction t using Impl.pstep.induct with
  | case1 ty t ih =>
    simp only [noTApp] at h
    rw [Sb_tsubst_tvar_flip.pstep.eq_1, Impl.pstep.eq_1, ih h]
  | case2 a t1 t2 ih1 ih2 =>
    simp only [noTApp, Bool.and_eq_true] at h
    rw [Sb_tsubst_tvar_flip.pstep.eq_2, Impl.pstep.eq_2, ih1 h.1, ih2 h.2, Bridge.subst_eq,
      Bridge.fromMaybe_eq]
  | case3 t1 t2 h1 _ _ ih1 ih2 | case4 t1 t2 h1 _ ih1 ih2 =>
    simp only [noTApp, Bool.and_eq_true] at h
    rw [Sb_tsubst_tvar_flip.pstep.eq_3 _ _ h1, Impl.pstep.eq_3 _ _ h1, ih1 h.1, ih2 h.2,
      Bridge.fromMaybe_eq]
    cases Impl.pstep t1 <;> cases Impl.pstep t2 <;> rfl
  | case5 ty t ih =>
    simp only [noTApp] at h
    rw [Sb_tsubst_tvar_flip.pstep.eq_4, Impl.pstep.eq_4, ih h]
  | case6 => simp [noTApp] at h
  | case7 => simp [noTApp] at h
  | case8 t _ _ _ _ _ _ =>
    cases t <;> first | rfl | (exfalso; simp_all)

/-- FS on the footprint: no `TApp`, the same step and the same input type. -/
theorem fs_of_noTApp (x : Input) (h : noTApp x.t = true) :
    Sb_tsubst_tvar_flip.pstep x.t = Sf.pstep x.t ∧
      Sb_tsubst_tvar_flip.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  ⟨pstep_eq_of_noTApp h, getTyp_eq_of_noTApp h⟩

/-! ## Factoring: on the footprint the reduct has no `TApp` either, so P = Pf -/

theorem noTApp_shift {x : Int} {t : Term} (h : noTApp t = true) : noTApp (Impl.shift x t) = true := by
  induction t generalizing x <;> simp_all [Impl.shift, noTApp] <;> split <;> rfl

theorem noTApp_shiftTyp {x : Nat} {t : Term} (h : noTApp t = true) :
    noTApp (Impl.shiftTyp x t) = true := by
  induction t generalizing x <;> simp_all [Impl.shiftTyp, noTApp]

theorem noTApp_subst {x : Nat} {t u : Term} (ht : noTApp t = true) (hu : noTApp u = true) :
    noTApp (Impl.subst t x u) = true := by
  induction t generalizing x u with
  | Var y =>
    simp only [Impl.subst]
    split
    · rfl
    · split
      · exact hu
      · rfl
  | Abs ty t ih => simp only [noTApp] at ht; exact ih ht (noTApp_shift hu)
  | App t1 t2 ih1 ih2 =>
    simp only [noTApp, Bool.and_eq_true] at ht
    simp only [Impl.subst, noTApp, ih1 ht.1 hu, ih2 ht.2 hu, Bool.and_self]
  | TAbs ty t ih => simp only [noTApp] at ht; exact ih ht (noTApp_shiftTyp hu)
  | TApp _ _ _ => simp [noTApp] at ht

theorem noTApp_fromMaybe {t : Term} {o : Option Term} (ht : noTApp t = true)
    (ho : ∀ t', o = some t' → noTApp t' = true) : noTApp (Impl.fromMaybe t o) = true := by
  cases o with
  | none => exact ht
  | some t' => exact ho t' rfl

theorem noTApp_pstep {t t' : Term} (h : noTApp t = true) (hs : Impl.pstep t = some t') :
    noTApp t' = true := by
  induction t using Impl.pstep.induct generalizing t' with
  | case1 ty t ih =>
    simp only [noTApp] at h
    rw [Impl.pstep.eq_1] at hs
    cases hb : Impl.pstep t with
    | none => rw [hb] at hs; cases hs
    | some b =>
      rw [hb] at hs; cases hs
      simp only [noTApp]; exact ih h hb
  | case2 a t1 t2 ih1 ih2 =>
    simp only [noTApp, Bool.and_eq_true] at h
    rw [Impl.pstep.eq_2] at hs
    cases hs
    exact noTApp_subst (noTApp_fromMaybe h.1 (fun _ hb => ih1 h.1 hb))
      (noTApp_fromMaybe h.2 (fun _ hb => ih2 h.2 hb))
  | case3 t1 t2 h1 _ _ ih1 ih2 | case4 t1 t2 h1 _ ih1 ih2 =>
    simp only [noTApp, Bool.and_eq_true] at h
    rw [Impl.pstep.eq_3 _ _ h1] at hs
    have a1 := noTApp_fromMaybe h.1 (fun _ hb => ih1 h.1 hb)
    have a2 := noTApp_fromMaybe h.2 (fun _ hb => ih2 h.2 hb)
    revert hs a1 a2
    cases Impl.pstep t1 <;> cases Impl.pstep t2 <;> intro hs a1 a2 <;> simp at hs <;>
      (subst hs; simp only [noTApp, a1, a2, Bool.and_self])
  | case5 ty t ih =>
    simp only [noTApp] at h
    rw [Impl.pstep.eq_4] at hs
    cases hb : Impl.pstep t with
    | none => rw [hb] at hs; cases hs
    | some b =>
      rw [hb] at hs; cases hs
      simp only [noTApp]; exact ih h hb
  | case6 => simp [noTApp] at h
  | case7 => simp [noTApp] at h
  | case8 t _ _ _ _ _ _ =>
    cases t <;> first | (simp [Impl.pstep] at hs; done) | (exfalso; simp_all)

theorem typeCheck_eq_of_noTApp {e : Env} {t : Term} {T : Typ} (h : noTApp t = true) :
    Sb_tsubst_tvar_flip.typeCheck e t T = Impl.typeCheck e t T := by
  unfold Sb_tsubst_tvar_flip.typeCheck Impl.typeCheck
  rw [getTyp_eq_of_noTApp h, Bridge.subCheck_eq]
  cases Impl.getTyp 1000 e t <;> rfl

/-- Factoring lemma for the footprint: on an input without `TApp` the buggy and the base code
compute the same `prop_SinglePreserve` (step, input type and the reduct's verdict), so P = Pf. -/
theorem prop_eq_of_noTApp {t : Term} (h : noTApp t = true) :
    SpecSb_tsubst_tvar_flip.prop_SinglePreserve t = SpecSf.prop_SinglePreserve t := by
  unfold SpecSb_tsubst_tvar_flip.prop_SinglePreserve SpecSf.prop_SinglePreserve
  rw [getTyp_eq_of_noTApp h, pstep_eq_of_noTApp h]
  cases Impl.getTyp 40 .Empty t with
  | none => rfl
  | some T =>
    cases hs : Impl.pstep t with
    | none => rfl
    | some t' =>
      simp only [SpecLibSb_tsubst_tvar_flip.mtypeCheck, SpecLib.mtypeCheck]
      rw [typeCheck_eq_of_noTApp (noTApp_pstep h hs)]

theorem P_iff_Pf_of_noTApp (x : Input) (h : noTApp x.t = true) : P x ↔ Pf x := by
  unfold P Pf; rw [prop_eq_of_noTApp h]

/-- The footprint is not exact: `(ΛX.λz:X.z)[Top]` has a `TApp`, yet both codes agree on it. -/
theorem noTApp_not_exact :
    let w : Term := TApp (TAbs Top (Abs (TVar 0) (Var 0))) Top
    Valid ⟨w⟩ ∧ noTApp w = false ∧ Sb_tsubst_tvar_flip.pstep w = Sf.pstep w ∧
      Sb_tsubst_tvar_flip.getTyp 40 .Empty w = Sf.getTyp 40 .Empty w := by
  unfold Valid; decide

/-! ## b lies outside the footprint -/

theorem polyRedex_hasTApp {n : Nat} {t : Term} (h : polyRedexMentionsOutermost n t = true) :
    noTApp t = false := by
  induction t generalizing n with
  | Var _ => simp [polyRedexMentionsOutermost] at h
  | Abs _ t ih => simp only [polyRedexMentionsOutermost] at h; simp [noTApp, ih h]
  | TAbs _ t ih => simp only [polyRedexMentionsOutermost] at h; simp [noTApp, ih h]
  | App t1 t2 ih1 ih2 =>
    simp only [polyRedexMentionsOutermost, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [noTApp, ih1 h]
    · simp [noTApp, ih2 h]
  | TApp _ _ _ => rfl

/-- Every member of b has a `TApp`: clause (2) by its shape; clause (1) because without `TApp`
the buggy checker is the base checker, whose types are closed (`Lib.Typed.wf`). -/
theorem member_hasTApp (x : Input) (hm : member x = true) : noTApp x.t = false := by
  cases hn : noTApp x.t
  · rfl
  · exfalso
    simp only [member, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
    rcases hm with ⟨_, he⟩ | ⟨_, hp⟩
    · unfold checkerTypeEscapes at he
      rw [getTyp_eq_of_noTApp hn] at he
      split at he
      · rename_i T hT
        have hw := (Lib.typed_of_getTyp hT).wf.2
        rw [Lib.wfTyp_eq] at hw
        simp only [Lib.nb] at hw
        rw [typMentionsUnbound_eq, hw] at he; cases he
      · cases he
    · rw [polyRedex_hasTApp hp] at hn; cases hn

end SystemF.Claims.tsubst_tvar_flip
