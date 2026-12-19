import EtnaLean.SystemF.Claims.subst_typ_tabs_no_incr.Bridge
import EtnaLean.SystemF.Claims.subst_typ_tabs_no_incr.Pred
import EtnaLean.SystemF.Variants.SpecSb_subst_typ_tabs_no_incr
import EtnaLean.SystemF.Variants.SpecSf
import EtnaLean.SystemF.Lib.Preserve
/-!
# SystemF/subst_typ_tabs_no_incr: fix soundness and its quantification

The mutation changes only the `TAbs` clause of `substTyp` (the cutoff is not incremented under a
type binder). The checker does not call `substTyp`, so:

* **FS-checker is trivial** (`fs_checker`): `Sb.getTyp = Sf.getTyp` for every input
  (`Bridge.getTyp_eq`); likewise `Sb.typeCheck = Sf.typeCheck`, so there are no reduct-side
  checker differences, and `P` reads the buggy code only through `Sb.pstep` (`P_factor`).
* **FS-step** is about `pstep` alone. The changed clause is reached exactly when the (stepped) body
  of a contracted type-application redex has a `TAbs`. A pure, syntactic sufficient condition is
  `tappBodiesNoTAbs`: no type-application redex `TApp (TAbs _ body) _` of the input has a `TAbs` in
  its `body` (`pstep_eq_of_tappBodiesNoTAbs`, for every term). b lies inside its complement
  (`tappBodiesNoTAbs_false_of_member`: every hit of b sits under a spine `TAbs`), and the
  condition is not exact (witnesses in `Claims.lean`).
-/

namespace SystemF.Claims.subst_typ_tabs_no_incr.FS
open SystemF Typ Term Env

/-! ## The checker: trivial component -/

theorem mtypeCheck_eq :
    SpecLibSb_subst_typ_tabs_no_incr.mtypeCheck = SpecLibSf.mtypeCheck := by
  funext o ty
  cases o <;> simp [SpecLibSb_subst_typ_tabs_no_incr.mtypeCheck, SpecLib.mtypeCheck,
    Bridge.typeCheck_eq]

/-- **FS-checker**, for every input (not only `member x = false`): the buggy checker is the base
checker. -/
theorem fs_checker (x : Input) :
    Sb_subst_typ_tabs_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t := by
  rw [Bridge.getTyp_eq]

/-- **Factoring lemma**: `P` (on the buggy code) is `SinglePreserve` with the base checker applied
to the buggy step, so it reads the buggy code only through `Sb.pstep`. -/
theorem P_factor (x : Input) :
    P x ↔ Etna.Holds (match Sf.getTyp 40 .Empty x.t with
      | none => none
      | some ty => some (SpecLibSf.mtypeCheck (Sb_subst_typ_tabs_no_incr.pstep x.t) ty)) := by
  unfold P SpecSb_subst_typ_tabs_no_incr.prop_SinglePreserve
  rw [Bridge.getTyp_eq, mtypeCheck_eq]
  cases Impl.getTyp 40 .Empty x.t <;> rfl

/-- When the steps agree, `P` and `Pf` agree. -/
theorem P_iff_Pf_of_pstep_eq (x : Input)
    (h : Sb_subst_typ_tabs_no_incr.pstep x.t = Sf.pstep x.t) : P x ↔ Pf x := by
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

/-- The head of a type application, if it is a type abstraction, has a `TAbs`-free body. -/
def tappHeadNoTAbs : Term → Bool
  | TAbs _ body => noTAbs body
  | _ => true

/-- No type-application redex `TApp (TAbs _ body) _` of the term has a `TAbs` in `body`. -/
def tappBodiesNoTAbs : Term → Bool
  | Var _ => true
  | Abs _ t => tappBodiesNoTAbs t
  | App t1 t2 => tappBodiesNoTAbs t1 && tappBodiesNoTAbs t2
  | TAbs _ t => tappBodiesNoTAbs t
  | TApp t _ => tappHeadNoTAbs t && tappBodiesNoTAbs t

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
theorem substTyp_eq_of_noTAbs {t : Term} (h : noTAbs t = true) (x : Nat) (U : Typ) :
    Sb_subst_typ_tabs_no_incr.substTyp t x U = Impl.substTyp t x U := by
  induction t generalizing x U with
  | Var y => rfl
  | Abs _ _ ih =>
    simp only [Sb_subst_typ_tabs_no_incr.substTyp, Impl.substTyp, Bridge.tsubst_eq]
    rw [ih h]
  | App _ _ iha ihb =>
    simp only [noTAbs, Bool.and_eq_true] at h
    simp only [Sb_subst_typ_tabs_no_incr.substTyp, Impl.substTyp, iha h.1, ihb h.2]
  | TAbs _ _ => simp [noTAbs] at h
  | TApp _ _ ih =>
    simp only [Sb_subst_typ_tabs_no_incr.substTyp, Impl.substTyp, Bridge.tsubst_eq]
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

/-- **FS-step under `tappBodiesNoTAbs`**, for every term. -/
theorem pstep_eq_of_tappBodiesNoTAbs : ∀ (t : Term), tappBodiesNoTAbs t = true →
    Sb_subst_typ_tabs_no_incr.pstep t = Impl.pstep t := by
  intro t
  induction t using Sb_subst_typ_tabs_no_incr.pstep.induct with
  | case1 ty t ih =>
    intro h
    rw [Sb_subst_typ_tabs_no_incr.pstep.eq_1, Impl.pstep.eq_1, ih h]
  | case2 a t1 t2 ih1 ih2 =>
    intro h
    simp only [tappBodiesNoTAbs, Bool.and_eq_true] at h
    rw [Sb_subst_typ_tabs_no_incr.pstep.eq_2, Impl.pstep.eq_2, ih1 h.1, ih2 h.2,
      Bridge.fromMaybe_eq, Bridge.subst_eq]
  | case3 t1 t2 hne _ _ ih1 ih2 | case4 t1 t2 hne _ ih1 ih2 =>
    intro h
    simp only [tappBodiesNoTAbs, Bool.and_eq_true] at h
    rw [Sb_subst_typ_tabs_no_incr.pstep.eq_3 _ _ hne, Impl.pstep.eq_3 _ _ hne, ih1 h.1, ih2 h.2,
      Bridge.fromMaybe_eq]
    cases Impl.pstep t1 <;> cases Impl.pstep t2 <;> rfl
  | case5 ty t ih =>
    intro h
    rw [Sb_subst_typ_tabs_no_incr.pstep.eq_4, Impl.pstep.eq_4, ih h]
  | case6 a t ty ih =>
    intro h
    simp only [tappBodiesNoTAbs, tappHeadNoTAbs, Bool.and_eq_true] at h
    rw [Sb_subst_typ_tabs_no_incr.pstep.eq_5, Impl.pstep.eq_5, ih h.2, Bridge.fromMaybe_eq,
      substTyp_eq_of_noTAbs (noTAbs_fromMaybe h.1 (noTAbs_pstep t))]
  | case7 t ty hne ih =>
    intro h
    simp only [tappBodiesNoTAbs, Bool.and_eq_true] at h
    rw [Sb_subst_typ_tabs_no_incr.pstep.eq_6 _ _ hne, Impl.pstep.eq_6 _ _ hne, ih h.2]
  | case8 t h1 h2 h3 h4 h5 h6 =>
    intro _
    rw [Sb_subst_typ_tabs_no_incr.pstep.eq_7 t h1 h2 h3 h4 h5 h6,
      Impl.pstep.eq_7 t h1 h2 h3 h4 h5 h6]

/-- **FS (the pair) under `tappBodiesNoTAbs`**. -/
theorem fs_of_tappBodiesNoTAbs (x : Input) (h : tappBodiesNoTAbs x.t = true) :
    Sb_subst_typ_tabs_no_incr.pstep x.t = Sf.pstep x.t ∧
      Sb_subst_typ_tabs_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  ⟨pstep_eq_of_tappBodiesNoTAbs x.t h, fs_checker x⟩

/-! ## b lies in the complement of the condition -/

/-- Without a spine `TAbs`, no annotation sits under a spine type binder, so `spineHit` fails. -/
theorem spineHit_false_of_noTAbs (pa : Option Typ) : ∀ (u : Term) (xs : List (Typ × Nat))
    (ty : Option Typ), (∀ i s ds, lookupAnn xs i = some (s, ds) → ds = 0) → noTAbs u = true →
    spineHit pa 0 xs ty u = false
  | Abs s t, xs, ty, hxs, hn => by
    simp only [spineHit]
    refine spineHit_false_of_noTAbs pa t ((s, 0) :: xs) _ (fun i s' ds hl => ?_) hn
    cases i with
    | zero => simp only [lookupAnn, Option.some.injEq, Prod.mk.injEq] at hl; exact hl.2.symm
    | succ i => exact hxs i s' ds hl
  | TAbs _ _, _, _, _, hn => by simp [noTAbs] at hn
  | Var j, xs, ty, hxs, _ => by
    rw [spineHit.eq_3 _ _ _ _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)]
    simp only [headElims]
    split
    · rename_i s ds hl; simp [hxs _ _ _ hl]
    · rfl
  | App t1 t2, xs, ty, hxs, _ => by
    rw [spineHit.eq_3 _ _ _ _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)]
    split
    · split
      · rename_i s ds hl; simp [hxs _ _ _ hl]
      · rfl
    · rfl
  | TApp t1 U, xs, ty, hxs, _ => by
    rw [spineHit.eq_3 _ _ _ _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)]
    split
    · split
      · rename_i s ds hl; simp [hxs _ _ _ hl]
      · rfl
    · rfl

theorem tappBodiesNoTAbs_false_of_redexHit : ∀ (t : Term) (e : Env) (ty : Option Typ),
    redexHit e ty t = true → tappBodiesNoTAbs t = false
  | Abs s t, e, ty, h => by
    simpa [tappBodiesNoTAbs] using
      tappBodiesNoTAbs_false_of_redexHit t _ _ (by simpa [redexHit] using h)
  | TAbs s t, e, ty, h => by
    simpa [tappBodiesNoTAbs] using
      tappBodiesNoTAbs_false_of_redexHit t _ _ (by simpa [redexHit] using h)
  | TApp (TAbs B body) a, e, ty, h => by
    simp only [redexHit] at h
    cases hn : noTAbs body with
    | false => simp [tappBodiesNoTAbs, tappHeadNoTAbs, hn]
    | true =>
      rw [spineHit_false_of_noTAbs _ body [] ty (fun _ _ _ hl => by simp [lookupAnn] at hl) hn]
        at h
      cases h
  | Var _, _, _, h => by simp [redexHit] at h
  | App _ _, _, _, h => by simp [redexHit] at h
  | TApp (Var _) _, _, _, h => by simp [redexHit] at h
  | TApp (Abs _ _) _, _, _, h => by simp [redexHit] at h
  | TApp (App _ _) _, _, _, h => by simp [redexHit] at h
  | TApp (TApp _ _) _, _, _, h => by simp [redexHit] at h

/-- b ⊆ ¬`tappBodiesNoTAbs`. -/
theorem tappBodiesNoTAbs_false_of_member (x : Input) (h : member x = true) :
    tappBodiesNoTAbs x.t = false :=
  tappBodiesNoTAbs_false_of_redexHit x.t _ _ h

end SystemF.Claims.subst_typ_tabs_no_incr.FS
