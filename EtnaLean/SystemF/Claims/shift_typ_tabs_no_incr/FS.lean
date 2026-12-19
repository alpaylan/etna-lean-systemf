import EtnaLean.SystemF.Claims.shift_typ_tabs_no_incr.Bridge
import EtnaLean.SystemF.Claims.shift_typ_tabs_no_incr.Pred
import EtnaLean.SystemF.Claims.shift_typ_tabs_no_incr.BS
import EtnaLean.SystemF.Variants.SpecSb_shift_typ_tabs_no_incr
import EtnaLean.SystemF.Variants.SpecSf
import EtnaLean.SystemF.Lib.Preserve
/-!
# SystemF/shift_typ_tabs_no_incr: fix soundness and its quantification

The mutation changes only the `TAbs` clause of `shiftTyp` (no `1 + x` under a type binder of the
shifted term). `subst` calls `shiftTyp 0` when it goes under a type binder, and `pstep` calls
`subst`. The checker never calls `shiftTyp`, so:

* **FS-checker is trivial** (`fs_checker`): `Sb.getTyp = Sf.getTyp` for every input
  (`Bridge.getTyp_eq`); likewise `Sb.typeCheck = Sf.typeCheck`, so there are no reduct-side
  checker differences, and `P` reads the buggy code only through `Sb.pstep` (`P_factor`).
* **FS-step** is about `pstep` alone. The changed clause matters only when a β-redex's stepped
  body has a `TAbs` above an occurrence of the substituted variable and the stepped argument has a
  `TAbs` whose scope holds an annotation naming it. A pure, syntactic sufficient condition is
  `redexesTAbsFree`: in every β-redex `App (Abs _ body) arg` of the input, `body` or `arg` has no
  `TAbs` (`pstep_eq_of_redexesTAbsFree`, for every term). b lies inside its complement
  (`redexesTAbsFree_false_of_member`); the condition is not exact (witnesses in `Claims.lean`).
-/

namespace SystemF.Claims.shift_typ_tabs_no_incr.FS
open SystemF Typ Term Env

/-! ## The checker: trivial component -/

theorem mtypeCheck_eq :
    SpecLibSb_shift_typ_tabs_no_incr.mtypeCheck = SpecLibSf.mtypeCheck := by
  funext o ty
  cases o <;> simp [SpecLibSb_shift_typ_tabs_no_incr.mtypeCheck, SpecLib.mtypeCheck,
    Bridge.typeCheck_eq]

/-- **FS-checker**, for every input (not only `member x = false`): the buggy checker is the base
checker. -/
theorem fs_checker (x : Input) :
    Sb_shift_typ_tabs_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t := by
  rw [Bridge.getTyp_eq]

/-- **Factoring lemma**: `P` (on the buggy code) is `SinglePreserve` with the base checker applied
to the buggy step, so it reads the buggy code only through `Sb.pstep`. -/
theorem P_factor (x : Input) :
    P x ↔ Etna.Holds (match Sf.getTyp 40 .Empty x.t with
      | none => none
      | some ty => some (SpecLibSf.mtypeCheck (Sb_shift_typ_tabs_no_incr.pstep x.t) ty)) := by
  unfold P SpecSb_shift_typ_tabs_no_incr.prop_SinglePreserve
  rw [Bridge.getTyp_eq, mtypeCheck_eq]
  cases Impl.getTyp 40 .Empty x.t <;> rfl

/-- When the steps agree, `P` and `Pf` agree. -/
theorem P_iff_Pf_of_pstep_eq (x : Input)
    (h : Sb_shift_typ_tabs_no_incr.pstep x.t = Sf.pstep x.t) : P x ↔ Pf x := by
  rw [P_factor, h]
  unfold Pf Spec.prop_SinglePreserve
  cases Impl.getTyp 40 .Empty x.t <;> rfl

/-! ## The step: a syntactic sufficient condition -/

/-- The term has no `TAbs`. -/
def tabsFree : Term → Bool
  | Var _ => true
  | Abs _ t => tabsFree t
  | App t1 t2 => tabsFree t1 && tabsFree t2
  | TAbs _ _ => false
  | TApp t _ => tabsFree t

/-- If `t1` is an abstraction (so `App t1 t2` is a β-redex), its body or `t2` has no `TAbs`. -/
def redexHeadOK : Term → Term → Bool
  | Abs _ body, t2 => tabsFree body || tabsFree t2
  | _, _ => true

/-- In every β-redex `App (Abs _ body) arg` of the term, `body` or `arg` has no `TAbs`. -/
def redexesTAbsFree : Term → Bool
  | Var _ => true
  | Abs _ t => redexesTAbsFree t
  | App t1 t2 => redexHeadOK t1 t2 && redexesTAbsFree t1 && redexesTAbsFree t2
  | TAbs _ t => redexesTAbsFree t
  | TApp t _ => redexesTAbsFree t

theorem tabsFree_shift {t : Term} (h : tabsFree t = true) (x : Int) :
    tabsFree (Impl.shift x t) = true := by
  induction t generalizing x with
  | Var y => simp only [Impl.shift]; split <;> rfl
  | Abs _ _ ih => exact ih h _
  | App _ _ iha ihb =>
    simp only [tabsFree, Bool.and_eq_true] at h
    simp only [Impl.shift, tabsFree, iha h.1, ihb h.2, Bool.and_self]
  | TAbs _ _ => simp [tabsFree] at h
  | TApp _ _ ih => exact ih h x

theorem tabsFree_shiftTyp {t : Term} (h : tabsFree t = true) (x : Nat) :
    tabsFree (Impl.shiftTyp x t) = true := by
  induction t generalizing x with
  | Var y => rfl
  | Abs _ _ ih => exact ih h _
  | App _ _ iha ihb =>
    simp only [tabsFree, Bool.and_eq_true] at h
    simp only [Impl.shiftTyp, tabsFree, iha h.1, ihb h.2, Bool.and_self]
  | TAbs _ _ => simp [tabsFree] at h
  | TApp _ _ ih => exact ih h x

theorem tabsFree_substTyp {t : Term} (h : tabsFree t = true) (c : Nat) (U : Typ) :
    tabsFree (Impl.substTyp t c U) = true := by
  induction t generalizing c U with
  | Var _ => rfl
  | Abs _ _ ih => exact ih h _ _
  | App _ _ iha ihb =>
    simp only [tabsFree, Bool.and_eq_true] at h
    simp only [Impl.substTyp, tabsFree, iha h.1, ihb h.2, Bool.and_self]
  | TAbs _ _ => simp [tabsFree] at h
  | TApp _ _ ih => exact ih h _ _

theorem tabsFree_subst {t u : Term} (h : tabsFree t = true) (hu : tabsFree u = true) (x : Nat) :
    tabsFree (Impl.subst t x u) = true := by
  induction t generalizing x u with
  | Var y =>
    simp only [Impl.subst]
    split
    · rfl
    · split
      · exact hu
      · rfl
  | Abs _ _ ih => exact ih h (tabsFree_shift hu 0) _
  | App _ _ iha ihb =>
    simp only [tabsFree, Bool.and_eq_true] at h
    simp only [Impl.subst, tabsFree, iha h.1 hu, ihb h.2 hu, Bool.and_self]
  | TAbs _ _ => simp [tabsFree] at h
  | TApp _ _ ih => exact ih h hu x

/-- On a `TAbs`-free term the changed clause of `shiftTyp` is never reached. -/
theorem shiftTyp_eq_of_tabsFree {t : Term} (h : tabsFree t = true) (x : Nat) :
    Sb_shift_typ_tabs_no_incr.shiftTyp x t = Impl.shiftTyp x t := by
  induction t generalizing x with
  | Var y => rfl
  | Abs _ _ ih =>
    simp only [Sb_shift_typ_tabs_no_incr.shiftTyp, Impl.shiftTyp, Bridge.tshift_eq, ih h]
  | App _ _ iha ihb =>
    simp only [tabsFree, Bool.and_eq_true] at h
    simp only [Sb_shift_typ_tabs_no_incr.shiftTyp, Impl.shiftTyp, iha h.1, ihb h.2]
  | TAbs _ _ => simp [tabsFree] at h
  | TApp _ _ ih =>
    simp only [Sb_shift_typ_tabs_no_incr.shiftTyp, Impl.shiftTyp, Bridge.tshift_eq, ih h]

/-- Substituting into a `TAbs`-free body never calls `shiftTyp`. -/
theorem subst_eq_of_tabsFree_body {t : Term} (h : tabsFree t = true) (x : Nat) (u : Term) :
    Sb_shift_typ_tabs_no_incr.subst t x u = Impl.subst t x u := by
  induction t generalizing x u with
  | Var y => rfl
  | Abs _ _ ih =>
    simp only [Sb_shift_typ_tabs_no_incr.subst, Impl.subst, Bridge.shift_eq]
    rw [ih h]
  | App _ _ iha ihb =>
    simp only [tabsFree, Bool.and_eq_true] at h
    simp only [Sb_shift_typ_tabs_no_incr.subst, Impl.subst, iha h.1, ihb h.2]
  | TAbs _ _ => simp [tabsFree] at h
  | TApp _ _ ih =>
    simp only [Sb_shift_typ_tabs_no_incr.subst, Impl.subst]
    rw [ih h]

/-- Substituting a `TAbs`-free argument: every `shiftTyp` it meets is the base one. -/
theorem subst_eq_of_tabsFree_arg (t : Term) {u : Term} (hu : tabsFree u = true) (x : Nat) :
    Sb_shift_typ_tabs_no_incr.subst t x u = Impl.subst t x u := by
  induction t generalizing x u with
  | Var y => rfl
  | Abs _ _ ih =>
    simp only [Sb_shift_typ_tabs_no_incr.subst, Impl.subst, Bridge.shift_eq]
    rw [ih (tabsFree_shift hu 0)]
  | App _ _ iha ihb =>
    simp only [Sb_shift_typ_tabs_no_incr.subst, Impl.subst, iha hu, ihb hu]
  | TAbs _ _ ih =>
    simp only [Sb_shift_typ_tabs_no_incr.subst, Impl.subst, shiftTyp_eq_of_tabsFree hu]
    rw [ih (tabsFree_shiftTyp hu 0)]
  | TApp _ _ ih =>
    simp only [Sb_shift_typ_tabs_no_incr.subst, Impl.subst]
    rw [ih hu]

theorem tabsFree_fromMaybe {t : Term} (h : tabsFree t = true)
    (ih : tabsFree t = true → ∀ t', Impl.pstep t = some t' → tabsFree t' = true) :
    tabsFree (Impl.fromMaybe t (Impl.pstep t)) = true := by
  cases hs : Impl.pstep t with
  | none => exact h
  | some t' => exact ih h t' hs

/-- The base step keeps a term `TAbs`-free. -/
theorem tabsFree_pstep : ∀ (t : Term), tabsFree t = true → ∀ t', Impl.pstep t = some t' →
    tabsFree t' = true := by
  intro t
  induction t using Impl.pstep.induct with
  | case1 ty t ih =>
    intro h t' hs
    obtain ⟨b, hb, rfl⟩ := Lib.pstep_abs_some hs
    exact ih h b hb
  | case2 a t1 t2 ih1 ih2 =>
    intro h t' hs
    simp only [tabsFree, Bool.and_eq_true] at h
    rw [Impl.pstep.eq_2] at hs
    cases hs
    exact tabsFree_subst (tabsFree_fromMaybe h.1 ih1) (tabsFree_fromMaybe h.2 ih2) 0
  | case3 t1 t2 hne _ _ ih1 ih2 | case4 t1 t2 hne _ ih1 ih2 =>
    intro h t' hs
    simp only [tabsFree, Bool.and_eq_true] at h
    rw [Lib.pstep_app_some (fun a b hab => hne a b hab) hs]
    simp only [tabsFree, tabsFree_fromMaybe h.1 ih1, tabsFree_fromMaybe h.2 ih2, Bool.and_self]
  | case5 => intro h; simp [tabsFree] at h
  | case6 => intro h; simp [tabsFree] at h
  | case7 t ty hne ih =>
    intro h t' hs
    obtain ⟨b, hb, rfl⟩ := Lib.pstep_tapp_some (fun a b hab => hne a b hab) hs
    exact ih h b hb
  | case8 t h1 h2 h3 h4 h5 h6 =>
    intro _ t' hs
    rw [Impl.pstep.eq_7 t h1 h2 h3 h4 h5 h6] at hs
    cases hs

/-- **FS-step under `redexesTAbsFree`**, for every term. -/
theorem pstep_eq_of_redexesTAbsFree : ∀ (t : Term), redexesTAbsFree t = true →
    Sb_shift_typ_tabs_no_incr.pstep t = Impl.pstep t := by
  intro t
  induction t using Sb_shift_typ_tabs_no_incr.pstep.induct with
  | case1 ty t ih =>
    intro h
    rw [Sb_shift_typ_tabs_no_incr.pstep.eq_1, Impl.pstep.eq_1, ih h]
  | case2 a t1 t2 ih1 ih2 =>
    intro h
    simp only [redexesTAbsFree, redexHeadOK, Bool.and_eq_true, Bool.or_eq_true] at h
    rw [Sb_shift_typ_tabs_no_incr.pstep.eq_2, Impl.pstep.eq_2, ih1 h.1.2, ih2 h.2,
      Bridge.fromMaybe_eq]
    rcases h.1.1 with hb | ha
    · rw [subst_eq_of_tabsFree_body (tabsFree_fromMaybe hb (tabsFree_pstep t1))]
    · rw [subst_eq_of_tabsFree_arg _ (tabsFree_fromMaybe ha (tabsFree_pstep t2))]
  | case3 t1 t2 hne _ _ ih1 ih2 | case4 t1 t2 hne _ ih1 ih2 =>
    intro h
    simp only [redexesTAbsFree, Bool.and_eq_true] at h
    rw [Sb_shift_typ_tabs_no_incr.pstep.eq_3 _ _ hne, Impl.pstep.eq_3 _ _ hne, ih1 h.1.2, ih2 h.2,
      Bridge.fromMaybe_eq]
    cases Impl.pstep t1 <;> cases Impl.pstep t2 <;> rfl
  | case5 ty t ih =>
    intro h
    rw [Sb_shift_typ_tabs_no_incr.pstep.eq_4, Impl.pstep.eq_4, ih h]
  | case6 a t ty ih =>
    intro h
    rw [Sb_shift_typ_tabs_no_incr.pstep.eq_5, Impl.pstep.eq_5, ih h, Bridge.fromMaybe_eq,
      Bridge.substTyp_eq]
  | case7 t ty hne ih =>
    intro h
    rw [Sb_shift_typ_tabs_no_incr.pstep.eq_6 _ _ hne, Impl.pstep.eq_6 _ _ hne, ih h]
  | case8 t h1 h2 h3 h4 h5 h6 =>
    intro _
    rw [Sb_shift_typ_tabs_no_incr.pstep.eq_7 t h1 h2 h3 h4 h5 h6,
      Impl.pstep.eq_7 t h1 h2 h3 h4 h5 h6]

/-- **FS (the pair) under `redexesTAbsFree`**. -/
theorem fs_of_redexesTAbsFree (x : Input) (h : redexesTAbsFree x.t = true) :
    Sb_shift_typ_tabs_no_incr.pstep x.t = Sf.pstep x.t ∧
      Sb_shift_typ_tabs_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  ⟨pstep_eq_of_redexesTAbsFree x.t h, fs_checker x⟩

/-! ## b lies in the complement of the condition -/

/-- A `TAbs`-free body passes no type binder, so its occurrences are at `k = 0`, which `bodyHit`
rejects. -/
theorem bodyHit_false_of_tabsFree {arg : Term} (body : Term) (h : tabsFree body = true) :
    ∀ {x : Nat} {outs : List Typ}, bodyHit arg x 0 outs body = false := by
  induction body with
  | Var n => intro x outs; simp [bodyHit]
  | Abs _ t ih => intro x outs; exact ih h
  | App t u iht ihu =>
    intro x outs
    simp only [tabsFree, Bool.and_eq_true] at h
    by_cases hA : ∃ a s, t = Abs a s
    · obtain ⟨a, s, rfl⟩ := hA; rfl
    rw [BS.bodyHit_app u (fun a s e => hA ⟨a, s, e⟩), iht h.1, ihu h.2]; rfl
  | TAbs _ _ => simp [tabsFree] at h
  | TApp t ty ih =>
    intro x outs
    by_cases hA : ∃ a s, t = TAbs a s
    · obtain ⟨a, s, rfl⟩ := hA; rfl
    rw [BS.bodyHit_tapp ty (fun a s e => hA ⟨a, s, e⟩)]; exact ih h

/-- A `TAbs`-free argument has no own type binders, and `argHit` needs `i < bs.length`. -/
theorem argHit_false_of_tabsFree {k : Nat} {outs : List Typ} (A : Term) (h : tabsFree A = true) :
    argHit k outs [] A = false := by
  induction A with
  | Var n => rfl
  | Abs ty e ih =>
    cases ty with
    | TVar i => rw [BS.argHit_absTVar]; simp [ih h]
    | _ => exact ih h
  | App t u iht ihu =>
    simp only [tabsFree, Bool.and_eq_true] at h
    by_cases hA : ∃ a s, t = Abs a s
    · obtain ⟨a, s, rfl⟩ := hA; rfl
    rw [BS.argHit_app u (fun a s e => hA ⟨a, s, e⟩), iht h.1, ihu h.2]; rfl
  | TAbs _ _ => simp [tabsFree] at h
  | TApp t ty ih =>
    by_cases hA : ∃ a s, t = TAbs a s
    · obtain ⟨a, s, rfl⟩ := hA; rfl
    rw [BS.argHit_tapp ty (fun a s e => hA ⟨a, s, e⟩)]; exact ih h

/-- A hit body yields a hit argument. -/
theorem argHit_of_bodyHit {arg : Term} (body : Term) :
    ∀ {x k : Nat} {outs : List Typ}, bodyHit arg x k outs body = true →
      ∃ k' outs', argHit k' outs' [] arg = true := by
  induction body with
  | Var n =>
    intro x k outs h
    simp only [bodyHit, Bool.and_eq_true] at h
    exact ⟨k, outs, h.2⟩
  | Abs _ t ih => intro x k outs h; exact ih h
  | TAbs _ t ih => intro x k outs h; exact ih h
  | App t u iht ihu =>
    intro x k outs h
    by_cases hA : ∃ a s, t = Abs a s
    · obtain ⟨a, s, rfl⟩ := hA; simp [bodyHit] at h
    rw [BS.bodyHit_app u (fun a s e => hA ⟨a, s, e⟩), Bool.or_eq_true] at h
    rcases h with h | h
    · exact iht h
    · exact ihu h
  | TApp t ty ih =>
    intro x k outs h
    by_cases hA : ∃ a s, t = TAbs a s
    · obtain ⟨a, s, rfl⟩ := hA; simp [bodyHit] at h
    rw [BS.bodyHit_tapp ty (fun a s e => hA ⟨a, s, e⟩)] at h
    exact ih h

theorem redexesTAbsFree_false_of_hasHitRedex (t : Term) :
    ∀ {ctx : List Typ}, hasHitRedex ctx t = true → redexesTAbsFree t = false := by
  induction t with
  | Var _ => intro ctx h; simp [hasHitRedex] at h
  | Abs _ s ih => intro ctx h; exact ih h
  | TAbs _ s ih => intro ctx h; exact ih h
  | App t u iht ihu =>
    intro ctx h
    by_cases hA : ∃ a s, t = Abs a s
    · obtain ⟨a, body, rfl⟩ := hA
      have hb : bodyHit u 0 0 ctx body = true := h
      have h1 : tabsFree body = false := by
        cases hf : tabsFree body
        · rfl
        · rw [bodyHit_false_of_tabsFree body hf] at hb; cases hb
      have h2 : tabsFree u = false := by
        cases hf : tabsFree u
        · rfl
        · obtain ⟨k', outs', ha⟩ := argHit_of_bodyHit body hb
          rw [argHit_false_of_tabsFree u hf] at ha; cases ha
      simp [redexesTAbsFree, redexHeadOK, h1, h2]
    rw [BS.hasHitRedex_app u (fun a s e => hA ⟨a, s, e⟩), Bool.or_eq_true] at h
    simp only [redexesTAbsFree]
    rcases h with h | h
    · rw [iht h]; simp
    · rw [ihu h]; simp
  | TApp t ty ih =>
    intro ctx h
    by_cases hA : ∃ a s, t = TAbs a s
    · obtain ⟨a, s, rfl⟩ := hA; simp [hasHitRedex] at h
    rw [BS.hasHitRedex_tapp ty (fun a s e => hA ⟨a, s, e⟩)] at h
    exact ih h

/-- b ⊆ ¬`redexesTAbsFree`. -/
theorem redexesTAbsFree_false_of_member (x : Input) (h : member x = true) :
    redexesTAbsFree x.t = false :=
  redexesTAbsFree_false_of_hasHitRedex x.t h

end SystemF.Claims.shift_typ_tabs_no_incr.FS
