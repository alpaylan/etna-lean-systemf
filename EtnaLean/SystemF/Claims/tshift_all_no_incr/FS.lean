import EtnaLean.SystemF.Claims.tshift_all_no_incr.BS
/-!
# SystemF/tshift_all_no_incr: fix soundness (FS) and its quantification

FS over the pair (step, checker's verdict on the input):
`Valid x → member x = false → Sb.pstep x.t = Sf.pstep x.t ∧ Sb.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t`.

The mutation is in `tshift`'s `All` case, which the step reaches through `substTyp` / `tsubst` /
`shiftTyp` and the checker through `getVar` / `getBound` / `tsubst`, so neither conjunct is
trivial. Both are refuted (`fs_step_refuted`, `fs_checker_refuted`); `fsCheckerOnly` refutes
FS-checker on an input where FS-step holds.

Quantification: the two `tshift`s differ only on `All` types, so on a term whose annotations
contain no `All` (`annotFree`) every type the step and the checker shift is `All`-free, and both
codes agree on the step, the input type, and the reduct's verdict: `fs_of_annotFree`,
`prop_eq_of_annotFree` (P = Pf on such inputs). The footprint is sound but not exact
(`annotFree_not_exact`), and every member of b has an `All` annotation
(`member_not_annotFree`).
-/

namespace SystemF.Claims.tshift_all_no_incr
open SystemF Typ Term Env

/-! ## FS refuted -/

/-- `(ΛX. λy:(∀Z. X). y) [∀W. W]`: `substTyp` shifts `∀W. W` under the binder `∀Z`, and the
buggy `tshift` also raises its bound `W`. -/
def fsWitness : Term := TApp (TAbs Top (Abs (All Top (TVar 1)) (Var 0))) (All Top (TVar 0))

theorem fs_step_refuted :
    Valid ⟨fsWitness⟩ ∧ member ⟨fsWitness⟩ = false ∧
      Sb_tshift_all_no_incr.pstep fsWitness ≠ Sf.pstep fsWitness := by
  unfold Valid; decide

theorem fs_checker_refuted :
    Valid ⟨fsWitness⟩ ∧ member ⟨fsWitness⟩ = false ∧
      Sb_tshift_all_no_incr.getTyp 40 .Empty fsWitness ≠ Sf.getTyp 40 .Empty fsWitness := by
  unfold Valid; decide

/-- On `fsWitness` the buggy step and checker err consistently: P holds (a collateral change). -/
theorem fsWitness_P : P ⟨fsWitness⟩ := by
  unfold P Etna.Holds; decide

theorem fs_refuted : ∃ x, Valid x ∧ member x = false ∧
    ¬ (Sb_tshift_all_no_incr.pstep x.t = Sf.pstep x.t ∧
      Sb_tshift_all_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t) :=
  ⟨⟨fsWitness⟩, fs_step_refuted.1, fs_step_refuted.2.1, fun h => fs_step_refuted.2.2 h.1⟩

/-- `λx:(∀Y. Y). ΛT. x`: no redex (both steps are `none`), but the buggy checker types `x` under
`ΛT` as `∀Y. TVar 1`. P holds (vacuously: no reduct). -/
def fsCheckerOnly : Term := Abs (All Top (TVar 0)) (TAbs Top (Var 0))

theorem fsCheckerOnly_facts :
    Valid ⟨fsCheckerOnly⟩ ∧ member ⟨fsCheckerOnly⟩ = false ∧
      Sb_tshift_all_no_incr.pstep fsCheckerOnly = Sf.pstep fsCheckerOnly ∧
      Sb_tshift_all_no_incr.getTyp 40 .Empty fsCheckerOnly ≠ Sf.getTyp 40 .Empty fsCheckerOnly ∧
      P ⟨fsCheckerOnly⟩ := by
  unfold Valid P Etna.Holds; decide

/-- `λx:(∀Y. Y). (ΛX. x [X→X]) [⊤→⊤]` (OUTCOME.md, gap (iii)): not a member, yet P fails (the
comparison needs the substituted type; predicate incompleteness). -/
def missWitness : Term :=
  Abs (All Top (TVar 0)) (TApp (TAbs Top (TApp (Var 0) (Arr (TVar 0) (TVar 0)))) (Arr Top Top))

theorem missWitness_facts :
    Valid ⟨missWitness⟩ ∧ member ⟨missWitness⟩ = false ∧ ¬ P ⟨missWitness⟩ := by
  refine ⟨by unfold Valid; decide, ?_, by unfold P Etna.Holds; decide⟩
  simp [missWitness, member, spineHit, selfVarRedexBody, binderChain, selfVarAt, selfVarAll,
    decidingType, selfBoundRedex, clash]

/-! ## Footprint: no `All` in any annotation -/

/-- The type has no `All`. -/
def allFree : Typ → Bool
  | Top => true
  | TVar _ => true
  | Arr a b => allFree a && allFree b
  | All _ _ => false

/-- Every `All` of the type has an `All`-free bound (the types the checker builds from
`All`-free annotations). -/
def goodTyp : Typ → Bool
  | Top => true
  | TVar _ => true
  | Arr a b => goodTyp a && goodTyp b
  | All a b => allFree a && goodTyp b

/-- Every annotation of the term (an `Abs` type, a `TAbs` bound, a `TApp` argument) is
`All`-free. -/
def annotFree : Term → Bool
  | Var _ => true
  | Abs a t => allFree a && annotFree t
  | App t1 t2 => annotFree t1 && annotFree t2
  | TAbs c t => allFree c && annotFree t
  | TApp t a => annotFree t && allFree a

/-- Every entry of the environment is `All`-free. -/
def envFree : Env → Bool
  | .Empty => true
  | EVar e a => allFree a && envFree e
  | EBound e c => allFree c && envFree e

theorem goodTyp_of_allFree {t : Typ} (h : allFree t = true) : goodTyp t = true := by
  induction t <;> simp_all [allFree, goodTyp]

/-! ### Types -/

theorem tshift_eq_of_allFree {x : Nat} {t : Typ} (h : allFree t = true) :
    Sb_tshift_all_no_incr.tshift x t = Impl.tshift x t := by
  induction t generalizing x <;> simp_all [allFree, Sb_tshift_all_no_incr.tshift, Impl.tshift]

theorem allFree_tshift {x : Nat} {t : Typ} (h : allFree t = true) :
    allFree (Impl.tshift x t) = true := by
  induction t generalizing x with
  | TVar y => simp only [Impl.tshift]; split <;> rfl
  | _ => simp_all [allFree, Impl.tshift]

theorem tsubst_eq_of_allFree {x : Nat} {t u : Typ} (h : allFree u = true) :
    Sb_tshift_all_no_incr.tsubst t x u = Impl.tsubst t x u := by
  induction t generalizing x u with
  | All a b iha ihb =>
    simp only [Sb_tshift_all_no_incr.tsubst, Impl.tsubst, iha h, tshift_eq_of_allFree h,
      ihb (allFree_tshift h)]
  | _ => simp_all [Sb_tshift_all_no_incr.tsubst, Impl.tsubst]

theorem allFree_tsubst {x : Nat} {t u : Typ} (ht : allFree t = true) (hu : allFree u = true) :
    allFree (Impl.tsubst t x u) = true := by
  induction t generalizing x u with
  | TVar y =>
    simp only [Impl.tsubst]
    split
    · rfl
    · split
      · exact hu
      · rfl
  | _ => simp_all [allFree, Impl.tsubst]

theorem goodTyp_tsubst {x : Nat} {t u : Typ} (ht : goodTyp t = true) (hu : allFree u = true) :
    goodTyp (Impl.tsubst t x u) = true := by
  induction t generalizing x u with
  | TVar y =>
    simp only [Impl.tsubst]
    split
    · rfl
    · split
      · exact goodTyp_of_allFree hu
      · rfl
  | All a b iha ihb =>
    simp only [goodTyp, Bool.and_eq_true] at ht
    simp [Impl.tsubst, goodTyp, allFree_tsubst ht.1 hu, ihb ht.2 (allFree_tshift hu)]
  | _ => simp_all [goodTyp, Impl.tsubst]

/-! ### Terms and the step -/

theorem shift_eq : Sb_tshift_all_no_incr.shift = Impl.shift := by
  funext x t
  induction t generalizing x <;> simp_all [Sb_tshift_all_no_incr.shift, Impl.shift]

theorem fromMaybe_eq {α : Type} : @Sb_tshift_all_no_incr.fromMaybe α = @Impl.fromMaybe α := by
  funext a o
  cases o <;> rfl

theorem shiftTyp_eq_of_annotFree {x : Nat} {t : Term} (h : annotFree t = true) :
    Sb_tshift_all_no_incr.shiftTyp x t = Impl.shiftTyp x t := by
  induction t generalizing x <;>
    simp_all [annotFree, Sb_tshift_all_no_incr.shiftTyp, Impl.shiftTyp, tshift_eq_of_allFree]

theorem annotFree_shift {x : Int} {t : Term} (h : annotFree t = true) :
    annotFree (Impl.shift x t) = true := by
  induction t generalizing x <;> simp_all [Impl.shift, annotFree] <;> split <;> rfl

theorem annotFree_shiftTyp {x : Nat} {t : Term} (h : annotFree t = true) :
    annotFree (Impl.shiftTyp x t) = true := by
  induction t generalizing x <;> simp_all [Impl.shiftTyp, annotFree, allFree_tshift]

theorem subst_eq_of_annotFree {x : Nat} {t u : Term} (hu : annotFree u = true) :
    Sb_tshift_all_no_incr.subst t x u = Impl.subst t x u := by
  induction t generalizing x u with
  | Abs a t ih =>
    simp only [Sb_tshift_all_no_incr.subst, Impl.subst, shift_eq, ih (annotFree_shift hu)]
  | TAbs c t ih =>
    simp only [Sb_tshift_all_no_incr.subst, Impl.subst, shiftTyp_eq_of_annotFree hu,
      ih (annotFree_shiftTyp hu)]
  | _ => simp_all [Sb_tshift_all_no_incr.subst, Impl.subst]

theorem substTyp_eq_of_allFree {x : Nat} {t : Term} {u : Typ} (hu : allFree u = true) :
    Sb_tshift_all_no_incr.substTyp t x u = Impl.substTyp t x u := by
  induction t generalizing x u with
  | TAbs c t ih =>
    simp only [Sb_tshift_all_no_incr.substTyp, Impl.substTyp, tsubst_eq_of_allFree hu,
      tshift_eq_of_allFree hu, ih (allFree_tshift hu)]
  | _ => simp_all [Sb_tshift_all_no_incr.substTyp, Impl.substTyp, tsubst_eq_of_allFree]

theorem annotFree_subst {x : Nat} {t u : Term} (ht : annotFree t = true) (hu : annotFree u = true) :
    annotFree (Impl.subst t x u) = true := by
  induction t generalizing x u with
  | Var y =>
    simp only [Impl.subst]
    split
    · rfl
    · split
      · exact hu
      · rfl
  | Abs a t ih =>
    simp only [annotFree, Bool.and_eq_true] at ht
    simp [Impl.subst, annotFree, ht.1, ih ht.2 (annotFree_shift hu)]
  | App t1 t2 ih1 ih2 =>
    simp only [annotFree, Bool.and_eq_true] at ht
    simp [Impl.subst, annotFree, ih1 ht.1 hu, ih2 ht.2 hu]
  | TAbs c t ih =>
    simp only [annotFree, Bool.and_eq_true] at ht
    simp [Impl.subst, annotFree, ht.1, ih ht.2 (annotFree_shiftTyp hu)]
  | TApp t a ih =>
    simp only [annotFree, Bool.and_eq_true] at ht
    simp [Impl.subst, annotFree, ht.2, ih ht.1 hu]

theorem annotFree_substTyp {x : Nat} {t : Term} {u : Typ} (ht : annotFree t = true)
    (hu : allFree u = true) : annotFree (Impl.substTyp t x u) = true := by
  induction t generalizing x u with
  | Var y => rfl
  | Abs a t ih =>
    simp only [annotFree, Bool.and_eq_true] at ht
    simp [Impl.substTyp, annotFree, allFree_tsubst ht.1 hu, ih ht.2 hu]
  | App t1 t2 ih1 ih2 =>
    simp only [annotFree, Bool.and_eq_true] at ht
    simp [Impl.substTyp, annotFree, ih1 ht.1 hu, ih2 ht.2 hu]
  | TAbs c t ih =>
    simp only [annotFree, Bool.and_eq_true] at ht
    simp [Impl.substTyp, annotFree, allFree_tsubst ht.1 hu, ih ht.2 (allFree_tshift hu)]
  | TApp t a ih =>
    simp only [annotFree, Bool.and_eq_true] at ht
    simp [Impl.substTyp, annotFree, allFree_tsubst ht.2 hu, ih ht.1 hu]

theorem annotFree_fromMaybe {t : Term} {o : Option Term} (ht : annotFree t = true)
    (ho : ∀ t', o = some t' → annotFree t' = true) : annotFree (Impl.fromMaybe t o) = true := by
  cases o with
  | none => exact ht
  | some t' => exact ho t' rfl

theorem annotFree_pstep {t t' : Term} (h : annotFree t = true) (hs : Impl.pstep t = some t') :
    annotFree t' = true := by
  induction t using Impl.pstep.induct generalizing t' with
  | case1 ty t ih =>
    simp only [annotFree, Bool.and_eq_true] at h
    rw [Impl.pstep.eq_1] at hs
    cases hb : Impl.pstep t with
    | none => rw [hb] at hs; cases hs
    | some b =>
      rw [hb] at hs; cases hs
      simp only [annotFree, h.1, ih h.2 hb, Bool.and_self]
  | case2 a t1 t2 ih1 ih2 =>
    simp only [annotFree, Bool.and_eq_true] at h
    rw [Impl.pstep.eq_2] at hs
    cases hs
    exact annotFree_subst (annotFree_fromMaybe h.1.2 (fun _ hb => ih1 h.1.2 hb))
      (annotFree_fromMaybe h.2 (fun _ hb => ih2 h.2 hb))
  | case3 t1 t2 h1 _ _ ih1 ih2 | case4 t1 t2 h1 _ ih1 ih2 =>
    simp only [annotFree, Bool.and_eq_true] at h
    rw [Impl.pstep.eq_3 _ _ h1] at hs
    have a1 := annotFree_fromMaybe h.1 (fun _ hb => ih1 h.1 hb)
    have a2 := annotFree_fromMaybe h.2 (fun _ hb => ih2 h.2 hb)
    revert hs a1 a2
    cases Impl.pstep t1 <;> cases Impl.pstep t2 <;> intro hs a1 a2 <;> simp at hs <;>
      (subst hs; simp only [annotFree, a1, a2, Bool.and_self])
  | case5 ty t ih =>
    simp only [annotFree, Bool.and_eq_true] at h
    rw [Impl.pstep.eq_4] at hs
    cases hb : Impl.pstep t with
    | none => rw [hb] at hs; cases hs
    | some b =>
      rw [hb] at hs; cases hs
      simp only [annotFree, h.1, ih h.2 hb, Bool.and_self]
  | case6 a t ty ih =>
    simp only [annotFree, Bool.and_eq_true] at h
    rw [Impl.pstep.eq_5] at hs
    cases hs
    exact annotFree_substTyp (annotFree_fromMaybe h.1.2 (fun _ hb => ih h.1.2 hb)) h.2
  | case7 t ty h1 ih =>
    simp only [annotFree, Bool.and_eq_true] at h
    rw [Impl.pstep.eq_6 _ _ h1] at hs
    cases hb : Impl.pstep t with
    | none => rw [hb] at hs; cases hs
    | some b =>
      rw [hb] at hs; cases hs
      simp only [annotFree, h.2, ih h.1 hb, Bool.and_self]
  | case8 t _ _ _ _ _ _ =>
    cases t <;> first | (simp [Impl.pstep] at hs; done) | (exfalso; simp_all)

theorem pstep_eq_of_annotFree {t : Term} (h : annotFree t = true) :
    Sb_tshift_all_no_incr.pstep t = Impl.pstep t := by
  induction t using Impl.pstep.induct with
  | case1 ty t ih =>
    simp only [annotFree, Bool.and_eq_true] at h
    rw [Sb_tshift_all_no_incr.pstep.eq_1, Impl.pstep.eq_1, ih h.2]
  | case2 a t1 t2 ih1 ih2 =>
    simp only [annotFree, Bool.and_eq_true] at h
    rw [Sb_tshift_all_no_incr.pstep.eq_2, Impl.pstep.eq_2, ih1 h.1.2, ih2 h.2, fromMaybe_eq,
      subst_eq_of_annotFree
        (annotFree_fromMaybe h.2 (fun _ hb => annotFree_pstep h.2 hb))]
  | case3 t1 t2 h1 _ _ ih1 ih2 | case4 t1 t2 h1 _ ih1 ih2 =>
    simp only [annotFree, Bool.and_eq_true] at h
    rw [Sb_tshift_all_no_incr.pstep.eq_3 _ _ h1, Impl.pstep.eq_3 _ _ h1, ih1 h.1, ih2 h.2,
      fromMaybe_eq]
    cases Impl.pstep t1 <;> cases Impl.pstep t2 <;> rfl
  | case5 ty t ih =>
    simp only [annotFree, Bool.and_eq_true] at h
    rw [Sb_tshift_all_no_incr.pstep.eq_4, Impl.pstep.eq_4, ih h.2]
  | case6 a t ty ih =>
    simp only [annotFree, Bool.and_eq_true] at h
    rw [Sb_tshift_all_no_incr.pstep.eq_5, Impl.pstep.eq_5, ih h.1.2, fromMaybe_eq,
      substTyp_eq_of_allFree h.2]
  | case7 t ty h1 ih =>
    simp only [annotFree, Bool.and_eq_true] at h
    rw [Sb_tshift_all_no_incr.pstep.eq_6 _ _ h1, Impl.pstep.eq_6 _ _ h1, ih h.1]
  | case8 t _ _ _ _ _ _ =>
    cases t <;> first | rfl | (exfalso; simp_all)

/-! ### The checker -/

theorem getBound_eq_of_envFree {e : Env} (he : envFree e = true) (x : Nat) :
    Sb_tshift_all_no_incr.getBound e x = Impl.getBound e x ∧
      ∀ b, Impl.getBound e x = some b → allFree b = true := by
  induction e generalizing x with
  | Empty => simp [Sb_tshift_all_no_incr.getBound, Impl.getBound]
  | EVar e a ih =>
    simp only [envFree, Bool.and_eq_true] at he
    simpa [Sb_tshift_all_no_incr.getBound, Impl.getBound] using ih he.2 x
  | EBound e c ih =>
    simp only [envFree, Bool.and_eq_true] at he
    by_cases hx : x = 0
    · subst hx
      simp [Sb_tshift_all_no_incr.getBound, Impl.getBound, tshift_eq_of_allFree he.1,
        allFree_tshift he.1]
    · obtain ⟨h1, h2⟩ := ih he.2 (x - 1)
      simp only [Sb_tshift_all_no_incr.getBound, Impl.getBound, hx, ↓reduceIte, h1]
      cases hb : Impl.getBound e (x - 1) with
      | none => simp
      | some b => simp [tshift_eq_of_allFree (h2 b hb), allFree_tshift (h2 b hb)]

theorem getVar_eq_of_envFree {e : Env} (he : envFree e = true) (x : Nat) :
    Sb_tshift_all_no_incr.getVar e x = Impl.getVar e x ∧
      ∀ a, Impl.getVar e x = some a → allFree a = true := by
  induction e generalizing x with
  | Empty => simp [Sb_tshift_all_no_incr.getVar, Impl.getVar]
  | EVar e a ih =>
    simp only [envFree, Bool.and_eq_true] at he
    cases x with
    | zero => simp [Sb_tshift_all_no_incr.getVar, Impl.getVar, he.1]
    | succ x => simpa [Sb_tshift_all_no_incr.getVar, Impl.getVar] using ih he.2 x
  | EBound e c ih =>
    simp only [envFree, Bool.and_eq_true] at he
    obtain ⟨h1, h2⟩ := ih he.2 x
    simp only [Sb_tshift_all_no_incr.getVar, Impl.getVar, h1]
    cases hv : Impl.getVar e x with
    | none => simp
    | some a => simp [tshift_eq_of_allFree (h2 a hv), allFree_tshift (h2 a hv)]

theorem wfTyp_eq_of_envFree {e : Env} {t : Typ} (he : envFree e = true) (ht : goodTyp t = true) :
    Sb_tshift_all_no_incr.wfTyp e t = Impl.wfTyp e t := by
  induction t generalizing e with
  | Top => rfl
  | TVar x =>
    simp only [Sb_tshift_all_no_incr.wfTyp, Impl.wfTyp, (getBound_eq_of_envFree he x).1]
    cases Impl.getBound e x <;> rfl
  | Arr a b iha ihb =>
    simp only [goodTyp, Bool.and_eq_true] at ht
    simp only [Sb_tshift_all_no_incr.wfTyp, Impl.wfTyp, iha he ht.1, ihb he ht.2]
  | All a b iha ihb =>
    simp only [goodTyp, Bool.and_eq_true] at ht
    have he' : envFree (EBound e a) = true := by simp [envFree, ht.1, he]
    simp only [Sb_tshift_all_no_incr.wfTyp, Impl.wfTyp, iha he (goodTyp_of_allFree ht.1),
      ihb he' ht.2]

theorem wfEnv_eq_of_envFree {e : Env} (he : envFree e = true) :
    Sb_tshift_all_no_incr.wfEnv e = Impl.wfEnv e := by
  induction e with
  | Empty => rfl
  | EVar e a ih | EBound e a ih =>
    simp only [envFree, Bool.and_eq_true] at he
    simp only [Sb_tshift_all_no_incr.wfEnv, Impl.wfEnv, ih he.2,
      wfTyp_eq_of_envFree he.2 (goodTyp_of_allFree he.1)]

theorem subCheck_eq_of_envFree (n : Nat) : ∀ {e : Env} {s t : Typ}, envFree e = true →
    goodTyp s = true → goodTyp t = true →
    Sb_tshift_all_no_incr.subCheck n e s t = Impl.subCheck n e s t := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro e s t he hs ht
    cases t with
    | Top =>
      simp only [Sb_tshift_all_no_incr.subCheck, Impl.subCheck, wfEnv_eq_of_envFree he,
        wfTyp_eq_of_envFree he hs]
    | _ =>
      cases s with
      | TVar x =>
        obtain ⟨h1, h2⟩ := getBound_eq_of_envFree he x
        simp only [Sb_tshift_all_no_incr.subCheck, Impl.subCheck, wfEnv_eq_of_envFree he,
          wfTyp_eq_of_envFree he hs, h1]
        split
        · rfl
        · cases hb : Impl.getBound e x with
          | none => rfl
          | some b => exact ih he (goodTyp_of_allFree (h2 b hb)) ht
      | Arr s1 s2 =>
        simp only [goodTyp, Bool.and_eq_true] at hs ht
        simp only [Sb_tshift_all_no_incr.subCheck, Impl.subCheck]
        try rw [ih he ht.1 hs.1, ih he hs.2 ht.2]
      | All s1 s2 =>
        simp only [goodTyp, Bool.and_eq_true] at hs ht
        simp only [Sb_tshift_all_no_incr.subCheck, Impl.subCheck]
        try rw [ih he (goodTyp_of_allFree ht.1) (goodTyp_of_allFree hs.1),
          ih (by simp [envFree, ht.1, he]) hs.2 ht.2]
      | Top => simp only [Sb_tshift_all_no_incr.subCheck, Impl.subCheck]

theorem promoteTVar_eq_of_envFree (n : Nat) : ∀ {e : Env} {t : Typ}, envFree e = true →
    goodTyp t = true →
    Sb_tshift_all_no_incr.promoteTVar n e t = Impl.promoteTVar n e t ∧
      ∀ r, Impl.promoteTVar n e t = some r → goodTyp r = true := by
  induction n with
  | zero => intros; simp [Sb_tshift_all_no_incr.promoteTVar, Impl.promoteTVar]
  | succ n ih =>
    intro e t he ht
    cases t with
    | TVar x =>
      obtain ⟨h1, h2⟩ := getBound_eq_of_envFree he x
      simp only [Sb_tshift_all_no_incr.promoteTVar, Impl.promoteTVar, h1]
      cases hb : Impl.getBound e x with
      | none => simp
      | some b => exact ih he (goodTyp_of_allFree (h2 b hb))
    | _ =>
      simp only [Sb_tshift_all_no_incr.promoteTVar, Impl.promoteTVar, wfEnv_eq_of_envFree he,
        wfTyp_eq_of_envFree he ht]
      refine ⟨by first | rfl | trivial, fun r hr => ?_⟩
      split at hr
      · cases hr
      · cases hr; exact ht

theorem getTyp_eq_of_annotFree (n : Nat) {e : Env} {t : Term} (he : envFree e = true)
    (ht : annotFree t = true) :
    Sb_tshift_all_no_incr.getTyp n e t = Impl.getTyp n e t ∧
      ∀ T, Impl.getTyp n e t = some T → goodTyp T = true := by
  induction t generalizing e with
  | Var x =>
    obtain ⟨h1, h2⟩ := getVar_eq_of_envFree he x
    simp only [Sb_tshift_all_no_incr.getTyp, Impl.getTyp, wfEnv_eq_of_envFree he, h1]
    refine ⟨by first | rfl | trivial, fun T hT => ?_⟩
    split at hT
    · exact goodTyp_of_allFree (h2 T hT)
    · cases hT
  | Abs a t ih =>
    simp only [annotFree, Bool.and_eq_true] at ht
    obtain ⟨h1, h2⟩ := ih (e := EVar e a) (by simp [envFree, ht.1, he]) ht.2
    simp only [Sb_tshift_all_no_incr.getTyp, Impl.getTyp, h1]
    cases hb : Impl.getTyp n (EVar e a) t with
    | none => simp
    | some Tb => simp [goodTyp, goodTyp_of_allFree ht.1, h2 Tb hb]
  | TAbs c t ih =>
    simp only [annotFree, Bool.and_eq_true] at ht
    obtain ⟨h1, h2⟩ := ih (e := EBound e c) (by simp [envFree, ht.1, he]) ht.2
    simp only [Sb_tshift_all_no_incr.getTyp, Impl.getTyp, h1]
    cases hb : Impl.getTyp n (EBound e c) t with
    | none => simp
    | some Tb => simp [goodTyp, ht.1, h2 Tb hb]
  | App t1 t2 ih1 ih2 =>
    simp only [annotFree, Bool.and_eq_true] at ht
    obtain ⟨h1, g1⟩ := ih1 he ht.1
    obtain ⟨h2, g2⟩ := ih2 he ht.2
    simp only [Sb_tshift_all_no_incr.getTyp, Impl.getTyp, h1, h2]
    cases hb1 : Impl.getTyp n e t1 with
    | none => simp
    | some T1 =>
      obtain ⟨p1, pg⟩ := promoteTVar_eq_of_envFree n he (g1 T1 hb1)
      simp only [p1]
      cases hp : Impl.promoteTVar n e T1 with
      | none => simp
      | some P =>
        have hP := pg P hp
        cases P with
        | Arr P1 P2 =>
          simp only [goodTyp, Bool.and_eq_true] at hP
          cases hb2 : Impl.getTyp n e t2 with
          | none => simp
          | some T2 =>
            simp only [subCheck_eq_of_envFree n he (g2 T2 hb2) hP.1]
            refine ⟨by first | rfl | trivial, fun T hT => ?_⟩
            split at hT
            · cases hT; exact hP.2
            · cases hT
        | _ => simp
  | TApp t a ih =>
    simp only [annotFree, Bool.and_eq_true] at ht
    obtain ⟨h1, g1⟩ := ih he ht.1
    simp only [Sb_tshift_all_no_incr.getTyp, Impl.getTyp, h1]
    cases hb1 : Impl.getTyp n e t with
    | none => simp
    | some T1 =>
      obtain ⟨p1, pg⟩ := promoteTVar_eq_of_envFree n he (g1 T1 hb1)
      simp only [p1]
      cases hp : Impl.promoteTVar n e T1 with
      | none => simp
      | some P =>
        have hP := pg P hp
        cases P with
        | All P1 P2 =>
          simp only [goodTyp, Bool.and_eq_true] at hP
          simp only [subCheck_eq_of_envFree n he (goodTyp_of_allFree ht.2) (goodTyp_of_allFree hP.1),
            tsubst_eq_of_allFree ht.2]
          refine ⟨by first | rfl | trivial, fun T hT => ?_⟩
          split at hT
          · cases hT; exact goodTyp_tsubst hP.2 ht.2
          · cases hT
        | _ => simp

theorem typeCheck_eq_of_annotFree {t : Term} {T : Typ} (ht : annotFree t = true)
    (hT : goodTyp T = true) :
    Sb_tshift_all_no_incr.typeCheck .Empty t T = Impl.typeCheck .Empty t T := by
  obtain ⟨h1, h2⟩ := getTyp_eq_of_annotFree 1000 (e := .Empty) rfl ht
  unfold Sb_tshift_all_no_incr.typeCheck Impl.typeCheck
  rw [h1]
  cases hb : Impl.getTyp 1000 .Empty t with
  | none => rfl
  | some T' => exact subCheck_eq_of_envFree 1000 rfl (h2 T' hb) hT

/-- FS on the footprint: no `All` in any annotation, the same step and the same input type. -/
theorem fs_of_annotFree (x : Input) (h : annotFree x.t = true) :
    Sb_tshift_all_no_incr.pstep x.t = Sf.pstep x.t ∧
      Sb_tshift_all_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  ⟨pstep_eq_of_annotFree h, (getTyp_eq_of_annotFree 40 rfl h).1⟩

/-- Factoring lemma for the footprint: on an input without `All` annotations the buggy and the
base code compute the same `prop_SinglePreserve` (step, input type, and the reduct's verdict,
which both codes' checkers compute alike because the reduct has no `All` annotation either), so
P = Pf. -/
theorem prop_eq_of_annotFree {t : Term} (h : annotFree t = true) :
    SpecSb_tshift_all_no_incr.prop_SinglePreserve t = SpecSf.prop_SinglePreserve t := by
  unfold SpecSb_tshift_all_no_incr.prop_SinglePreserve SpecSf.prop_SinglePreserve
  obtain ⟨h1, h2⟩ := getTyp_eq_of_annotFree 40 (e := .Empty) rfl h
  rw [h1, pstep_eq_of_annotFree h]
  cases hT : Impl.getTyp 40 .Empty t with
  | none => rfl
  | some T =>
    cases hs : Impl.pstep t with
    | none => rfl
    | some t' =>
      simp only [SpecLibSb_tshift_all_no_incr.mtypeCheck, SpecLib.mtypeCheck]
      rw [typeCheck_eq_of_annotFree (annotFree_pstep h hs) (h2 T hT)]

theorem P_iff_Pf_of_annotFree (x : Input) (h : annotFree x.t = true) : P x ↔ Pf x := by
  unfold P Pf; rw [prop_eq_of_annotFree h]

/-- The footprint is not exact: `λx:(∀<:⊤. ⊤). x` has an `All` annotation, yet both codes agree
on it (the buggy `tshift` differs only on an `All` whose body has a variable at the cutoff). -/
theorem annotFree_not_exact :
    let w : Term := Abs (All Top Top) (Var 0)
    Valid ⟨w⟩ ∧ annotFree w = false ∧ Sb_tshift_all_no_incr.pstep w = Sf.pstep w ∧
      Sb_tshift_all_no_incr.getTyp 40 .Empty w = Sf.getTyp 40 .Empty w := by
  unfold Valid; decide

/-! ## b lies outside the footprint -/

/-- Along the spine, a hit names a term binder of `vs` annotated `∀X<:S. X`, or has the type
redex bound `∀X<:S. X` (`selfBoundRedex`): either way an `All` annotation. -/
theorem spineHit_not_annotFree (t : Term) : ∀ (bs vs : List Typ), spineHit bs vs t = true →
    annotFree t = true → ∃ a ∈ vs, allFree a = false := by
  induction t with
  | Abs a b ih =>
    intro bs vs h ht
    simp only [spineHit] at h
    simp only [annotFree, Bool.and_eq_true] at ht
    obtain ⟨a', ha', hf⟩ := ih bs (a :: vs) h ht.2
    rcases List.mem_cons.mp ha' with rfl | hm
    · rw [ht.1] at hf; cases hf
    · exact ⟨a', hm, hf⟩
  | TAbs c b ih =>
    intro bs vs h ht
    simp only [spineHit] at h
    simp only [annotFree, Bool.and_eq_true] at ht
    obtain ⟨a', ha', -⟩ := ih (c :: bs) [] h ht.2
    cases ha'
  | TApp t1 τ _ =>
    intro bs vs h ht
    have hsel : ∀ l j s, selfVarAt vs l j = some s → ∃ a ∈ vs, allFree a = false := by
      intro l j s hs
      obtain ⟨p, -, hp⟩ := selfVarAt_some hs
      exact ⟨_, List.mem_of_getElem? hp, rfl⟩
    cases t1 with
    | TAbs B body =>
      simp only [spineHit, Bool.or_eq_true] at h
      rcases h with h | h
      · unfold selfVarRedexBody at h
        split at h
        · split at h
          · exact hsel _ _ _ ‹_›
          · cases h
        · split at h
          · exact hsel _ _ _ ‹_›
          · cases h
        · cases h
      · unfold selfBoundRedex at h
        split at h
        · rename_i hB _
          rw [selfVarAll_some hB] at ht
          simp [annotFree, allFree] at ht
        · cases h
    | TApp t11 σ0 =>
      cases t11 with
      | TAbs B body0 =>
        cases body0 with
        | Var j =>
          simp only [spineHit, Bool.and_eq_true] at h
          obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h.1
          exact hsel _ _ _ hs
        | _ => simp [spineHit] at h
      | _ => simp [spineHit] at h
    | _ => simp [spineHit] at h
  | Var _ | App _ _ => intro bs vs h; simp [spineHit] at h

/-- Every member of b has an `All` annotation. -/
theorem member_not_annotFree (x : Input) (hm : member x = true) : annotFree x.t = false := by
  cases hf : annotFree x.t
  · rfl
  · obtain ⟨_, ha, _⟩ := spineHit_not_annotFree x.t [] [] hm hf
    cases ha

end SystemF.Claims.tshift_all_no_incr
