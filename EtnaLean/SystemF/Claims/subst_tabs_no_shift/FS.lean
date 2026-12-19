import EtnaLean.SystemF.Claims.subst_tabs_no_shift.Bridge
import EtnaLean.SystemF.Claims.subst_tabs_no_shift.BS
import EtnaLean.SystemF.Variants.SpecSb_subst_tabs_no_shift
import EtnaLean.SystemF.Variants.SpecSf
import EtnaLean.SystemF.Lib.Preserve
/-!
# SystemF/subst_tabs_no_shift: fix soundness and its quantification

The mutation changes only the `TAbs` clause of `subst` (the argument is not `shiftTyp 0`-shifted
when the substitution goes under a type binder). The checker does not call `subst`, so:

* **FS-checker is trivial** (`fs_checker`): `Sb.getTyp = Sf.getTyp` for every input
  (`Bridge.getTyp_eq`); likewise `Sb.typeCheck = Sf.typeCheck`, so there are no reduct-side
  checker differences, and `P` reads the buggy code only through `Sb.pstep` (`P_factor`).
* **FS-step** is about `pstep` alone. The changed clause is reached exactly when a β-redex's
  (stepped) body has a `TAbs` on the way to an occurrence of the substituted variable and the
  argument has a free type variable. A pure, syntactic sufficient condition is
  `redexBodiesNoTAbs`: no β-redex `App (Abs _ body) _` of the input has a `TAbs` in its `body`
  (`pstep_eq_of_redexBodiesNoTAbs`, for every term). b lies inside its complement
  (`redexBodiesNoTAbs_false_of_member`), and the condition is not exact (witness in `Claims.lean`).
-/

namespace SystemF.Claims.subst_tabs_no_shift.FS
open SystemF Typ Term Env

/-! ## The checker: trivial component -/

theorem mtypeCheck_eq :
    SpecLibSb_subst_tabs_no_shift.mtypeCheck = SpecLibSf.mtypeCheck := by
  funext o ty
  cases o <;> simp [SpecLibSb_subst_tabs_no_shift.mtypeCheck, SpecLib.mtypeCheck,
    Bridge.typeCheck_eq]

/-- **FS-checker**, for every input (not only `member x = false`): the buggy checker is the base
checker. -/
theorem fs_checker (x : Input) :
    Sb_subst_tabs_no_shift.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t := by
  rw [Bridge.getTyp_eq]

/-- **Factoring lemma**: `P` (on the buggy code) is `SinglePreserve` with the base checker applied
to the buggy step, so it reads the buggy code only through `Sb.pstep`. -/
theorem P_factor (x : Input) :
    P x ↔ Etna.Holds (match Sf.getTyp 40 .Empty x.t with
      | none => none
      | some ty => some (SpecLibSf.mtypeCheck (Sb_subst_tabs_no_shift.pstep x.t) ty)) := by
  unfold P SpecSb_subst_tabs_no_shift.prop_SinglePreserve
  rw [Bridge.getTyp_eq, mtypeCheck_eq]
  cases Impl.getTyp 40 .Empty x.t <;> rfl

/-- When the steps agree, `P` and `Pf` agree. -/
theorem P_iff_Pf_of_pstep_eq (x : Input)
    (h : Sb_subst_tabs_no_shift.pstep x.t = Sf.pstep x.t) : P x ↔ Pf x := by
  rw [P_factor, h]
  unfold Pf Spec.prop_SinglePreserve
  cases Impl.getTyp 40 .Empty x.t <;> rfl

/-! ## The step: a syntactic sufficient condition -/

/-- The term has no `TAbs`. -/
def noTAbs : Term → Bool
  | Var _ => true
  | Abs _ t => noTAbs t
  | App t1 t2 => noTAbs t1 && noTAbs t2
  | TAbs _ _ => false
  | TApp t _ => noTAbs t

/-- The head of an application, if it is an abstraction, has a `TAbs`-free body. -/
def redexHeadNoTAbs : Term → Bool
  | Abs _ body => noTAbs body
  | _ => true

/-- No β-redex `App (Abs _ body) _` of the term has a `TAbs` in `body`. -/
def redexBodiesNoTAbs : Term → Bool
  | Var _ => true
  | Abs _ t => redexBodiesNoTAbs t
  | App t1 t2 => redexHeadNoTAbs t1 && redexBodiesNoTAbs t1 && redexBodiesNoTAbs t2
  | TAbs _ t => redexBodiesNoTAbs t
  | TApp t _ => redexBodiesNoTAbs t

theorem noTAbs_shift {t : Term} (h : noTAbs t = true) (x : Int) : noTAbs (Impl.shift x t) = true := by
  induction t generalizing x with
  | Var y => simp only [Impl.shift]; split <;> rfl
  | Abs _ _ ih => exact ih h _
  | App _ _ iha ihb =>
    simp only [noTAbs, Bool.and_eq_true] at h
    simp only [Impl.shift, noTAbs, iha h.1, ihb h.2, Bool.and_self]
  | TAbs _ _ => simp [noTAbs] at h
  | TApp _ _ ih => exact ih h x

theorem noTAbs_substTyp {t : Term} (h : noTAbs t = true) (c : Nat) (U : Typ) :
    noTAbs (Impl.substTyp t c U) = true := by
  induction t generalizing c U with
  | Var _ => rfl
  | Abs _ _ ih => exact ih h _ _
  | App _ _ iha ihb =>
    simp only [noTAbs, Bool.and_eq_true] at h
    simp only [Impl.substTyp, noTAbs, iha h.1, ihb h.2, Bool.and_self]
  | TAbs _ _ => simp [noTAbs] at h
  | TApp _ _ ih => exact ih h _ _

theorem noTAbs_subst {t u : Term} (h : noTAbs t = true) (hu : noTAbs u = true) (x : Nat) :
    noTAbs (Impl.subst t x u) = true := by
  induction t generalizing x u with
  | Var y =>
    simp only [Impl.subst]
    split
    · rfl
    · split
      · exact hu
      · rfl
  | Abs _ _ ih => exact ih h (noTAbs_shift hu 0) _
  | App _ _ iha ihb =>
    simp only [noTAbs, Bool.and_eq_true] at h
    simp only [Impl.subst, noTAbs, iha h.1 hu, ihb h.2 hu, Bool.and_self]
  | TAbs _ _ => simp [noTAbs] at h
  | TApp _ _ ih => exact ih h hu x

/-- On a `TAbs`-free term the changed clause is never reached. -/
theorem subst_eq_of_noTAbs {t : Term} (h : noTAbs t = true) (x : Nat) (u : Term) :
    Sb_subst_tabs_no_shift.subst t x u = Impl.subst t x u := by
  induction t generalizing x u with
  | Var y => rfl
  | Abs _ _ ih =>
    simp only [Sb_subst_tabs_no_shift.subst, Impl.subst, Bridge.shift_eq]
    rw [ih h]
  | App _ _ iha ihb =>
    simp only [noTAbs, Bool.and_eq_true] at h
    simp only [Sb_subst_tabs_no_shift.subst, Impl.subst, iha h.1, ihb h.2]
  | TAbs _ _ => simp [noTAbs] at h
  | TApp _ _ ih =>
    simp only [Sb_subst_tabs_no_shift.subst, Impl.subst]
    rw [ih h]

theorem noTAbs_fromMaybe {t : Term} (h : noTAbs t = true)
    (ih : noTAbs t = true → ∀ t', Impl.pstep t = some t' → noTAbs t' = true) :
    noTAbs (Impl.fromMaybe t (Impl.pstep t)) = true := by
  cases hs : Impl.pstep t with
  | none => exact h
  | some t' => exact ih h t' hs

/-- The base step keeps a term `TAbs`-free. -/
theorem noTAbs_pstep : ∀ (t : Term), noTAbs t = true → ∀ t', Impl.pstep t = some t' →
    noTAbs t' = true := by
  intro t
  induction t using Impl.pstep.induct with
  | case1 ty t ih =>
    intro h t' hs
    obtain ⟨b, hb, rfl⟩ := Lib.pstep_abs_some hs
    exact ih h b hb
  | case2 a t1 t2 ih1 ih2 =>
    intro h t' hs
    simp only [noTAbs, Bool.and_eq_true] at h
    rw [Impl.pstep.eq_2] at hs
    cases hs
    exact noTAbs_subst (noTAbs_fromMaybe h.1 ih1) (noTAbs_fromMaybe h.2 ih2) 0
  | case3 t1 t2 hne _ _ ih1 ih2 | case4 t1 t2 hne _ ih1 ih2 =>
    intro h t' hs
    simp only [noTAbs, Bool.and_eq_true] at h
    rw [Lib.pstep_app_some (fun a b hab => hne a b hab) hs]
    simp only [noTAbs, noTAbs_fromMaybe h.1 ih1, noTAbs_fromMaybe h.2 ih2, Bool.and_self]
  | case5 => intro h; simp [noTAbs] at h
  | case6 => intro h; simp [noTAbs] at h
  | case7 t ty hne ih =>
    intro h t' hs
    obtain ⟨b, hb, rfl⟩ := Lib.pstep_tapp_some (fun a b hab => hne a b hab) hs
    exact ih h b hb
  | case8 t h1 h2 h3 h4 h5 h6 =>
    intro _ t' hs
    rw [Impl.pstep.eq_7 t h1 h2 h3 h4 h5 h6] at hs
    cases hs

/-- **FS-step under `redexBodiesNoTAbs`**, for every term. -/
theorem pstep_eq_of_redexBodiesNoTAbs : ∀ (t : Term), redexBodiesNoTAbs t = true →
    Sb_subst_tabs_no_shift.pstep t = Impl.pstep t := by
  intro t
  induction t using Sb_subst_tabs_no_shift.pstep.induct with
  | case1 ty t ih =>
    intro h
    rw [Sb_subst_tabs_no_shift.pstep.eq_1, Impl.pstep.eq_1, ih h]
  | case2 a t1 t2 ih1 ih2 =>
    intro h
    simp only [redexBodiesNoTAbs, redexHeadNoTAbs, Bool.and_eq_true] at h
    rw [Sb_subst_tabs_no_shift.pstep.eq_2, Impl.pstep.eq_2, ih1 h.1.2, ih2 h.2, Bridge.fromMaybe_eq,
      subst_eq_of_noTAbs (noTAbs_fromMaybe h.1.1 (noTAbs_pstep t1))]
  | case3 t1 t2 hne _ _ ih1 ih2 | case4 t1 t2 hne _ ih1 ih2 =>
    intro h
    simp only [redexBodiesNoTAbs, Bool.and_eq_true] at h
    rw [Sb_subst_tabs_no_shift.pstep.eq_3 _ _ hne, Impl.pstep.eq_3 _ _ hne, ih1 h.1.2, ih2 h.2,
      Bridge.fromMaybe_eq]
    cases Impl.pstep t1 <;> cases Impl.pstep t2 <;> rfl
  | case5 ty t ih =>
    intro h
    rw [Sb_subst_tabs_no_shift.pstep.eq_4, Impl.pstep.eq_4, ih h]
  | case6 a t ty ih =>
    intro h
    rw [Sb_subst_tabs_no_shift.pstep.eq_5, Impl.pstep.eq_5, ih h, Bridge.fromMaybe_eq,
      Bridge.substTyp_eq]
  | case7 t ty hne ih =>
    intro h
    rw [Sb_subst_tabs_no_shift.pstep.eq_6 _ _ hne, Impl.pstep.eq_6 _ _ hne, ih h]
  | case8 t h1 h2 h3 h4 h5 h6 =>
    intro _
    rw [Sb_subst_tabs_no_shift.pstep.eq_7 t h1 h2 h3 h4 h5 h6, Impl.pstep.eq_7 t h1 h2 h3 h4 h5 h6]

/-- **FS (the pair) under `redexBodiesNoTAbs`**. -/
theorem fs_of_redexBodiesNoTAbs (x : Input) (h : redexBodiesNoTAbs x.t = true) :
    Sb_subst_tabs_no_shift.pstep x.t = Sf.pstep x.t ∧
      Sb_subst_tabs_no_shift.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  ⟨pstep_eq_of_redexBodiesNoTAbs x.t h, fs_checker x⟩

/-! ## b lies in the complement of the condition -/

theorem chain_tabs {i : Nat} : ∀ (body : Term) (a tb : Nat), chainReturnsVar i body a tb = true →
    noTAbs body = true → i < tb
  | Var _, _, _, hc, _ => by
    simp only [chainReturnsVar, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
  | Abs _ t, a, tb, hc, hn => chain_tabs t (a + 1) tb (by simpa [chainReturnsVar] using hc) hn
  | TAbs _ _, _, _, _, hn => by simp [noTAbs] at hn
  | App _ _, _, _, hc, _ => by simp [chainReturnsVar] at hc
  | TApp _ _, _, _, hc, _ => by simp [chainReturnsVar] at hc

theorem redexBodiesNoTAbs_false_of_underBinders : ∀ (t : Term), underBinders t = true →
    redexBodiesNoTAbs t = false
  | Abs _ s, hu => by
    simpa [redexBodiesNoTAbs] using
      redexBodiesNoTAbs_false_of_underBinders s (by simpa [underBinders] using hu)
  | TAbs _ s, hu => by
    simpa [redexBodiesNoTAbs] using
      redexBodiesNoTAbs_false_of_underBinders s (by simpa [underBinders] using hu)
  | TApp (TAbs _ s) _, hu => by
    simpa [redexBodiesNoTAbs] using
      redexBodiesNoTAbs_false_of_underBinders s (by simpa [underBinders] using hu)
  | App t1 t2, hu => by
    obtain ⟨A, body, arg, i, he, _, hcr⟩ :=
      BS.capturingRedex_true (t := App t1 t2) (by simpa [underBinders] using hu)
    cases he
    have hn : noTAbs body = false := by
      cases h : noTAbs body
      · rfl
      · exact absurd (chain_tabs body 0 0 hcr h) (Nat.not_lt_zero i)
    simp [redexBodiesNoTAbs, redexHeadNoTAbs, hn]
  | Var _, hu => by simp [underBinders, capturingRedex] at hu
  | TApp (Var _) _, hu => by simp [underBinders, capturingRedex] at hu
  | TApp (Abs _ _) _, hu => by simp [underBinders, capturingRedex] at hu
  | TApp (App _ _) _, hu => by simp [underBinders, capturingRedex] at hu
  | TApp (TApp _ _) _, hu => by simp [underBinders, capturingRedex] at hu

/-- b ⊆ ¬`redexBodiesNoTAbs`. -/
theorem redexBodiesNoTAbs_false_of_member (x : Input) (h : member x = true) :
    redexBodiesNoTAbs x.t = false :=
  redexBodiesNoTAbs_false_of_underBinders x.t h

end SystemF.Claims.subst_tabs_no_shift.FS
