import EtnaLean.SystemF.Claims.shift_var_all.Pred
import EtnaLean.SystemF.Claims.shift_var_all.Bridge
import EtnaLean.SystemF.Claims.shift_var_all.Red
/-!
# SystemF/shift_var_all: fix soundness (FS) and its quantification

S is the pair (`pstep x.t`, `getTyp 40 .Empty x.t`).

* **FS-checker** is PROVED for every input, trivially: the mutation is in the term shift `shift`,
  which the type checker never calls (`Bridge.lean`, `getTyp_eq`). Not evidence about b.
* **FS-step** is REFUTED: `fsWitness` is valid, not a member, and the buggy step differs.
* **Quantification.** `argsClosed t`: the argument of every β-redex of `t` uses no variable bound
  by its own λs (`noLocal 0`). It is a pure input condition and a sufficient footprint:
  `argsClosed x.t → Sb x = Sf x` (both components, every input). b lies inside its complement
  (`member_argsClosed_false`). It is not exact (`argsClosed_not_exact`): a redex whose body uses its
  variable outside every λ substitutes the argument unshifted. Its complement minus b holds both
  collateral changes (`fsWitness`: the step differs, P holds) and misses of b
  (`missWitness`: P fails). P reads the step through the checker of the code under test, which is
  the base checker, so P and Pf differ only through the step (`P_iff_step`, `Pf_iff_step`): no
  reduct-side checker differences, and `P x ↔ Pf x` whenever `argsClosed x.t`.
-/

namespace SystemF.Claims.shift_var_all
open SystemF Typ Term Env

/-! ## FS-checker and FS-step -/

theorem fs_checker (x : Input) :
    Sb_shift_var_all.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t := by
  rw [getTyp_eq]

/-- `(λf:Top. λy:Top. f) (λz:Top. z)`: the buggy step gives `λy:Top. λz:Top. y`. -/
def fsWitness : Input := ⟨App (Abs Top (Abs Top (Var 1))) (Abs Top (Var 0))⟩

theorem fs_step_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧
      Sb_shift_var_all.pstep fsWitness.t ≠ Sf.pstep fsWitness.t := by
  unfold Valid; decide

theorem fs_refuted :
    ∃ x, Valid x ∧ member x = false ∧
      ¬ (Sb_shift_var_all.pstep x.t = Sf.pstep x.t ∧
        Sb_shift_var_all.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t) :=
  ⟨fsWitness, fs_step_refuted.1, fs_step_refuted.2.1, fun h => fs_step_refuted.2.2 h.1⟩

/-- The changed step does not change P here: a collateral change. -/
theorem fsWitness_P : P fsWitness := by
  unfold P Etna.Holds; decide

/-! ## The footprint condition -/

/-- `noLocal c s`: every occurrence `Var y` of `s` below `p` λs of `s` has `c + p ≤ y`; with
`c = 0`, `s` uses no variable bound by one of its own λs. -/
def noLocal : Nat → Term → Bool
  | c, Var y => decide (c ≤ y)
  | c, Abs _ t => noLocal (c + 1) t
  | c, App t1 t2 => noLocal c t1 && noLocal c t2
  | c, TAbs _ t => noLocal c t
  | c, TApp t _ => noLocal c t

/-- `argsClosed t`: the argument of every β-redex of `t` satisfies `noLocal 0`. -/
def argsClosed : Term → Bool
  | Var _ => true
  | Abs _ t => argsClosed t
  | App (Abs _ b) a => argsClosed b && argsClosed a && noLocal 0 a
  | App t1 t2 => argsClosed t1 && argsClosed t2
  | TAbs _ t => argsClosed t
  | TApp t _ => argsClosed t

theorem shift_eq_of_noLocal (s : Term) (c : Nat) (h : noLocal c s = true) :
    Sb_shift_var_all.shift (c : Int) s = Impl.shift (c : Int) s := by
  induction s generalizing c with
  | Var y =>
    simp only [noLocal, decide_eq_true_eq] at h
    simp [Sb_shift_var_all.shift, Impl.shift, h]
  | Abs T t ih =>
    simp only [noLocal] at h
    simp only [Sb_shift_var_all.shift, Impl.shift, Int.toNat_natCast]
    rw [Nat.add_comm 1 c, ih (c + 1) h]
  | App t1 t2 ih1 ih2 =>
    simp only [noLocal, Bool.and_eq_true] at h
    simp only [Sb_shift_var_all.shift, Impl.shift, ih1 c h.1, ih2 c h.2]
  | TAbs T t ih => simp only [noLocal] at h; simp only [Sb_shift_var_all.shift, Impl.shift, ih c h]
  | TApp t T ih => simp only [noLocal] at h; simp only [Sb_shift_var_all.shift, Impl.shift, ih c h]

theorem noLocal_sb_shift (s : Term) (c : Nat) (x : Int) (h : noLocal c s = true) :
    noLocal c (Sb_shift_var_all.shift x s) = true := by
  induction s generalizing c x with
  | Var y =>
    simp only [Sb_shift_var_all.shift, noLocal, decide_eq_true_eq] at h ⊢; omega
  | Abs T t ih => exact ih (c + 1) _ h
  | App t1 t2 ih1 ih2 =>
    simp only [Sb_shift_var_all.shift, noLocal, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 c x h.1, ih2 c x h.2⟩
  | TAbs T t ih => exact ih c x h
  | TApp t T ih => exact ih c x h

theorem noLocal_shiftTyp (s : Term) (c k : Nat) : noLocal c (Impl.shiftTyp k s) = noLocal c s := by
  induction s generalizing c k <;> simp [Impl.shiftTyp, noLocal, *]

theorem noLocal_substTyp (s : Term) (c k : Nat) (T : Typ) :
    noLocal c (Impl.substTyp s k T) = noLocal c s := by
  induction s generalizing c k T <;> simp [Impl.substTyp, noLocal, *]

/-- With a `noLocal 0` argument the buggy substitution is the base one. -/
theorem subst_eq_of_noLocal (t : Term) (x : Nat) (s : Term) (h : noLocal 0 s = true) :
    Sb_shift_var_all.subst t x s = Impl.subst t x s := by
  induction t generalizing x s with
  | Var y => rfl
  | Abs T t ih =>
    have h0 : Sb_shift_var_all.shift 0 s = Impl.shift 0 s := shift_eq_of_noLocal s 0 h
    have h1 : noLocal 0 (Impl.shift 0 s) = true := h0 ▸ noLocal_sb_shift s 0 0 h
    simp only [Sb_shift_var_all.subst, Impl.subst, h0, ih _ _ h1]
  | App t1 t2 ih1 ih2 => simp only [Sb_shift_var_all.subst, Impl.subst, ih1 x s h, ih2 x s h]
  | TAbs T t ih =>
    have h1 : noLocal 0 (Impl.shiftTyp 0 s) = true := by rw [noLocal_shiftTyp]; exact h
    simp only [Sb_shift_var_all.subst, Impl.subst, shiftTyp_eq, ih _ _ h1]
  | TApp t T ih => simp only [Sb_shift_var_all.subst, Impl.subst, ih x s h]

/-- A term without the variable `x` (`noLocal (c + 1)`, `x ≤ c`) loses one level by `subst`. -/
theorem noLocal_subst (B : Term) (c x : Nat) (A : Term) (h : noLocal (c + 1) B = true) (hx : x ≤ c) :
    noLocal c (Impl.subst B x A) = true := by
  induction B generalizing c x A with
  | Var y =>
    simp only [noLocal, decide_eq_true_eq] at h
    simp only [Impl.subst, show ¬ y < x by omega, show y ≠ x by omega, ite_false, noLocal,
      decide_eq_true_eq]
    omega
  | Abs T t ih =>
    simp only [Impl.subst, noLocal]
    rw [Nat.add_comm 1 x]; exact ih (c + 1) (x + 1) _ h (by omega)
  | App t1 t2 ih1 ih2 =>
    simp only [Impl.subst, noLocal, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 c x A h.1 hx, ih2 c x A h.2 hx⟩
  | TAbs T t ih => exact ih c x _ h hx
  | TApp t T ih => exact ih c x A h hx

theorem noLocal_app_iff (c : Nat) (t1 t2 : Term) :
    noLocal c (App t1 t2) = true ↔ noLocal c t1 = true ∧ noLocal c t2 = true := by
  simp [noLocal]

/-- The base code's local reduct keeps `noLocal c`. -/
theorem noLocal_fRed : ∀ (t : Term) (c : Nat), noLocal c t = true → noLocal c (fRed t) = true
  | Var _, _, h => h
  | Abs T t, c, h => by rw [fRed_abs]; exact noLocal_fRed t (c + 1) h
  | App (Abs T b) a, c, h => by
    simp only [noLocal, Bool.and_eq_true] at h
    rw [fRed_beta]
    exact noLocal_subst _ c 0 _ (noLocal_fRed b (c + 1) h.1) (Nat.zero_le c)
  | App (Var y) t2, c, h => by
    rw [fRed_app (by simp), noLocal_app_iff] at *
    exact ⟨noLocal_fRed _ c h.1, noLocal_fRed t2 c h.2⟩
  | App (App u v) t2, c, h => by
    rw [fRed_app (by simp), noLocal_app_iff] at *
    exact ⟨noLocal_fRed _ c h.1, noLocal_fRed t2 c h.2⟩
  | App (TAbs T u) t2, c, h => by
    rw [fRed_app (by simp), noLocal_app_iff] at *
    exact ⟨noLocal_fRed _ c h.1, noLocal_fRed t2 c h.2⟩
  | App (TApp u T) t2, c, h => by
    rw [fRed_app (by simp), noLocal_app_iff] at *
    exact ⟨noLocal_fRed _ c h.1, noLocal_fRed t2 c h.2⟩
  | TAbs T t, c, h => by rw [fRed_tabs]; exact noLocal_fRed t c h
  | TApp (TAbs T t) U, c, h => by
    rw [fRed_tbeta, noLocal_substTyp]; exact noLocal_fRed t c h
  | TApp (Var y) U, c, h => by rw [fRed_tapp (by simp)]; exact noLocal_fRed _ c h
  | TApp (Abs T u) U, c, h => by rw [fRed_tapp (by simp)]; exact noLocal_fRed _ c h
  | TApp (App u v) U, c, h => by rw [fRed_tapp (by simp)]; exact noLocal_fRed _ c h
  | TApp (TApp u T) U, c, h => by rw [fRed_tapp (by simp)]; exact noLocal_fRed _ c h

/-! ## The footprint condition is sufficient -/

theorem fromMaybe_eq : @Sb_shift_var_all.fromMaybe = @Impl.fromMaybe := by
  funext α a o; cases o <;> rfl

theorem pstep_eq_app {t1 t2 : Term} (h1 : ∀ T b, t1 ≠ Abs T b)
    (e1 : Sb_shift_var_all.pstep t1 = Impl.pstep t1) (e2 : Sb_shift_var_all.pstep t2 = Impl.pstep t2) :
    Sb_shift_var_all.pstep (App t1 t2) = Impl.pstep (App t1 t2) := by
  rw [Sb_shift_var_all.pstep.eq_3 _ _ (fun T b h => h1 T b h),
    Impl.pstep.eq_3 _ _ (fun T b h => h1 T b h), e1, e2, fromMaybe_eq]
  cases Impl.pstep t1 <;> cases Impl.pstep t2 <;> rfl

theorem pstep_eq_tapp {t : Term} {U : Typ} (h1 : ∀ T b, t ≠ TAbs T b)
    (e : Sb_shift_var_all.pstep t = Impl.pstep t) :
    Sb_shift_var_all.pstep (TApp t U) = Impl.pstep (TApp t U) := by
  rw [Sb_shift_var_all.pstep.eq_6 _ _ (fun T b h => h1 T b h),
    Impl.pstep.eq_6 _ _ (fun T b h => h1 T b h), e]

theorem pstep_eq_of_argsClosed :
    ∀ t : Term, argsClosed t = true → Sb_shift_var_all.pstep t = Impl.pstep t
  | Var _, _ => rfl
  | Abs T t, h => by
    rw [Sb_shift_var_all.pstep.eq_1, Impl.pstep.eq_1, pstep_eq_of_argsClosed t h]
  | App (Abs T b) a, h => by
    simp only [argsClosed, Bool.and_eq_true] at h
    rw [Sb_shift_var_all.pstep.eq_2, Impl.pstep.eq_2, pstep_eq_of_argsClosed b h.1.1,
      pstep_eq_of_argsClosed a h.1.2, fromMaybe_eq,
      subst_eq_of_noLocal _ _ _ (show noLocal 0 (Impl.fromMaybe a (Impl.pstep a)) = true from
        noLocal_fRed a 0 h.2)]
  | App (Var y) t2, h => by
    simp only [argsClosed, Bool.and_eq_true] at h
    exact pstep_eq_app (by simp) rfl (pstep_eq_of_argsClosed t2 (by simpa using h))
  | App (App u v) t2, h => by
    simp only [argsClosed, Bool.and_eq_true] at h
    exact pstep_eq_app (by simp) (pstep_eq_of_argsClosed _ h.1) (pstep_eq_of_argsClosed t2 h.2)
  | App (TAbs T u) t2, h => by
    simp only [argsClosed, Bool.and_eq_true] at h
    exact pstep_eq_app (by simp) (pstep_eq_of_argsClosed _ h.1) (pstep_eq_of_argsClosed t2 h.2)
  | App (TApp u T) t2, h => by
    simp only [argsClosed, Bool.and_eq_true] at h
    exact pstep_eq_app (by simp) (pstep_eq_of_argsClosed _ h.1) (pstep_eq_of_argsClosed t2 h.2)
  | TAbs T t, h => by
    rw [Sb_shift_var_all.pstep.eq_4, Impl.pstep.eq_4, pstep_eq_of_argsClosed t h]
  | TApp (TAbs T t) U, h => by
    rw [Sb_shift_var_all.pstep.eq_5, Impl.pstep.eq_5, pstep_eq_of_argsClosed t h, fromMaybe_eq,
      substTyp_eq]
  | TApp (Var y) U, h => pstep_eq_tapp (by simp) (pstep_eq_of_argsClosed _ h)
  | TApp (Abs T u) U, h => pstep_eq_tapp (by simp) (pstep_eq_of_argsClosed _ h)
  | TApp (App u v) U, h => pstep_eq_tapp (by simp) (pstep_eq_of_argsClosed _ h)
  | TApp (TApp u T) U, h => pstep_eq_tapp (by simp) (pstep_eq_of_argsClosed _ h)

/-- FS quantified: on `argsClosed` inputs the buggy pair is the base pair. -/
theorem fs_of_argsClosed (x : Input) (h : argsClosed x.t = true) :
    Sb_shift_var_all.pstep x.t = Sf.pstep x.t ∧
      Sb_shift_var_all.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  ⟨pstep_eq_of_argsClosed x.t h, fs_checker x⟩

/-! ## b lies inside the complement of the footprint condition -/

theorem noLocal_app (c : Nat) (t1 t2 : Term) :
    noLocal c (App t1 t2) = (noLocal c t1 && noLocal c t2) := rfl

theorem argBad_noLocal (bs : List (Typ × Env × List (Option Typ))) :
    ∀ (s : Term) (e : Env) (fl : List (Option Typ)) (as : List (Typ × Env × List (Option Typ))),
      argBad bs e fl as s = true → noLocal as.length s = false
  | Var _, _, _, _, h => by simp [argBad] at h
  | Abs T t, e, fl, as, h => by
    have := argBad_noLocal bs t _ _ _ h
    simpa [noLocal] using this
  | App (Abs T b) a, e, fl, as, h => by
    have h' : (topUse b 0 && argBad bs e fl as a) = true := h
    simp only [Bool.and_eq_true] at h'
    rw [noLocal_app, argBad_noLocal bs a e fl as h'.2, Bool.and_false]
  | App (Var k) u, e, fl, as, h => by
    have h' : (capturedWrong true bs as k || argBad bs e fl as u) = true := h
    simp only [Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · simp only [capturedWrong, Bool.and_eq_true, decide_eq_true_eq] at h'
      simp only [noLocal, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact Or.inl (by omega)
    · rw [noLocal_app, argBad_noLocal bs u e fl as h', Bool.and_false]
  | App (App u v) t2, e, fl, as, h => argBad_noLocal_app (argBad_noLocal bs _ e fl as)
      (argBad_noLocal bs t2 e fl as) h
  | App (TAbs T u) t2, e, fl, as, h => argBad_noLocal_app (argBad_noLocal bs _ e fl as)
      (argBad_noLocal bs t2 e fl as) h
  | App (TApp u T) t2, e, fl, as, h => argBad_noLocal_app (argBad_noLocal bs _ e fl as)
      (argBad_noLocal bs t2 e fl as) h
  | TAbs T t, e, fl, as, h => argBad_noLocal bs t _ _ _ h
  | TApp (TAbs T t) U, e, fl, as, h => argBad_noLocal bs t _ _ _ h
  | TApp (Var k) U, e, fl, as, h => by
    have h' : capturedWrong false bs as k = true := h
    simp only [capturedWrong, Bool.and_eq_true, decide_eq_true_eq] at h'
    simp only [noLocal, decide_eq_false_iff_not]; omega
  | TApp (Abs T u) U, e, fl, as, h => argBad_noLocal bs (Abs T u) e fl as h
  | TApp (App u v) U, e, fl, as, h => argBad_noLocal bs (App u v) e fl as h
  | TApp (TApp u T) U, e, fl, as, h => argBad_noLocal bs (TApp u T) e fl as h
where
  argBad_noLocal_app {e fl as} {t1 t2 : Term}
      (ih1 : argBad bs e fl as t1 = true → noLocal as.length t1 = false)
      (ih2 : argBad bs e fl as t2 = true → noLocal as.length t2 = false)
      (h : (argBad bs e fl as t1 || argBad bs e fl as t2) = true) :
      noLocal as.length (App t1 t2) = false := by
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · rw [noLocal_app, ih1 h, Bool.false_and]
    · rw [noLocal_app, ih2 h, Bool.and_false]

theorem bodyBad_noLocal (a : Term) (ea : Env) (fla : List (Option Typ)) :
    ∀ (s : Term) (e : Env) (fl : List (Option Typ)) (bs : List (Typ × Env × List (Option Typ))),
      bodyBad a ea fla e fl bs s = true → noLocal 0 a = false
  | Var y, e, fl, bs, h => by
    have h' : (y == bs.length && decide (bs.length > 0) && argBad bs ea fla [] a) = true := h
    simp only [Bool.and_eq_true] at h'
    simpa using argBad_noLocal bs a ea fla [] h'.2
  | Abs T t, e, fl, bs, h => bodyBad_noLocal a ea fla t _ _ _ h
  | App (Abs T b) a', e, fl, bs, h => by
    have h' : (topUse b 0 && bodyBad a ea fla e fl bs a') = true := h
    simp only [Bool.and_eq_true] at h'
    exact bodyBad_noLocal a ea fla a' e fl bs h'.2
  | App (Var k) u, e, fl, bs, h => bodyBad_noLocal_app (bodyBad_noLocal a ea fla _ e fl bs)
      (bodyBad_noLocal a ea fla u e fl bs) h
  | App (App u v) t2, e, fl, bs, h => bodyBad_noLocal_app (bodyBad_noLocal a ea fla _ e fl bs)
      (bodyBad_noLocal a ea fla t2 e fl bs) h
  | App (TAbs T u) t2, e, fl, bs, h => bodyBad_noLocal_app (bodyBad_noLocal a ea fla _ e fl bs)
      (bodyBad_noLocal a ea fla t2 e fl bs) h
  | App (TApp u T) t2, e, fl, bs, h => bodyBad_noLocal_app (bodyBad_noLocal a ea fla _ e fl bs)
      (bodyBad_noLocal a ea fla t2 e fl bs) h
  | TAbs T t, e, fl, bs, h => bodyBad_noLocal a ea fla t _ _ _ h
  | TApp (TAbs T t) U, e, fl, bs, h => bodyBad_noLocal a ea fla t _ _ _ h
  | TApp (Var k) U, e, fl, bs, h => bodyBad_noLocal a ea fla (Var k) e fl bs h
  | TApp (Abs T u) U, e, fl, bs, h => bodyBad_noLocal a ea fla (Abs T u) e fl bs h
  | TApp (App u v) U, e, fl, bs, h => bodyBad_noLocal a ea fla (App u v) e fl bs h
  | TApp (TApp u T) U, e, fl, bs, h => bodyBad_noLocal a ea fla (TApp u T) e fl bs h
where
  bodyBad_noLocal_app {e fl bs} {t1 t2 : Term}
      (ih1 : bodyBad a ea fla e fl bs t1 = true → noLocal 0 a = false)
      (ih2 : bodyBad a ea fla e fl bs t2 = true → noLocal 0 a = false)
      (h : (bodyBad a ea fla e fl bs t1 || bodyBad a ea fla e fl bs t2) = true) :
      noLocal 0 a = false := by
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih1 h
    · exact ih2 h

theorem argsClosed_app {t1 : Term} (h1 : ∀ T b, t1 ≠ Abs T b) (t2 : Term) :
    argsClosed (App t1 t2) = (argsClosed t1 && argsClosed t2) := by
  cases t1 <;> first | rfl | exact absurd rfl (h1 _ _)

theorem badSite_argsClosed :
    ∀ (t : Term) (e : Env) (fl : List (Option Typ)), badSite e fl t = true → argsClosed t = false
  | Var _, _, _, h => by simp [badSite] at h
  | Abs T t, e, fl, h => badSite_argsClosed t _ _ h
  | App (Abs T b) a, e, fl, h => by
    have h' : (bodyBad a e fl (EVar e T) fl [] b || badSite (EVar e T) fl b ||
        (topUse b 0 && badSite e fl a)) = true := h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h'
    show (argsClosed b && argsClosed a && noLocal 0 a) = false
    rcases h' with (h' | h') | h'
    · rw [bodyBad_noLocal a e fl b _ _ _ h', Bool.and_false]
    · rw [badSite_argsClosed b _ _ h', Bool.false_and, Bool.false_and]
    · rw [badSite_argsClosed a _ _ h'.2, Bool.and_false, Bool.false_and]
  | App (Var k) u, e, fl, h => badSite_argsClosed_app (by simp) (badSite_argsClosed _ e fl)
      (badSite_argsClosed u e fl) h
  | App (App u v) t2, e, fl, h => badSite_argsClosed_app (by simp) (badSite_argsClosed _ e fl)
      (badSite_argsClosed t2 e fl) h
  | App (TAbs T u) t2, e, fl, h => badSite_argsClosed_app (by simp) (badSite_argsClosed _ e fl)
      (badSite_argsClosed t2 e fl) h
  | App (TApp u T) t2, e, fl, h => badSite_argsClosed_app (by simp) (badSite_argsClosed _ e fl)
      (badSite_argsClosed t2 e fl) h
  | TAbs T t, e, fl, h => badSite_argsClosed t _ _ h
  | TApp (TAbs T t) U, e, fl, h => badSite_argsClosed t _ _ h
  | TApp (Var k) U, e, fl, h => badSite_argsClosed (Var k) e fl h
  | TApp (Abs T u) U, e, fl, h => badSite_argsClosed (Abs T u) e fl h
  | TApp (App u v) U, e, fl, h => badSite_argsClosed (App u v) e fl h
  | TApp (TApp u T) U, e, fl, h => badSite_argsClosed (TApp u T) e fl h
where
  badSite_argsClosed_app {e fl} {t1 t2 : Term} (h1 : ∀ T b, t1 ≠ Abs T b)
      (ih1 : badSite e fl t1 = true → argsClosed t1 = false)
      (ih2 : badSite e fl t2 = true → argsClosed t2 = false)
      (h : (badSite e fl t1 || badSite e fl t2) = true) : argsClosed (App t1 t2) = false := by
    rw [argsClosed_app h1]
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · rw [ih1 h, Bool.false_and]
    · rw [ih2 h, Bool.and_false]

/-- b lies in the complement of the footprint condition: `b ⊆ ¬argsClosed`. -/
theorem member_argsClosed_false (x : Input) (h : member x = true) : argsClosed x.t = false :=
  badSite_argsClosed x.t .Empty [] h

/-! ## The footprint condition is not exact; the complement minus b -/

/-- `(λf:Top. f) (λz:Top. z)` is not `argsClosed`, yet both codes step it alike (the argument is
substituted outside every λ, so it is not shifted). -/
def notExactWitness : Input := ⟨App (Abs Top (Var 0)) (Abs Top (Var 0))⟩

theorem argsClosed_not_exact :
    Valid notExactWitness ∧ argsClosed notExactWitness.t = false ∧
      Sb_shift_var_all.pstep notExactWitness.t = Sf.pstep notExactWitness.t := by
  unfold Valid; decide

/-- A miss of b (from OUTCOME.md, kind (i)): `ΛX<:Top. (λf:X→X. λ_:Top. f) (λx:X. x)`. -/
def missWitness : Input :=
  ⟨TAbs Top (App (Abs (Arr (TVar 0) (TVar 0)) (Abs Top (Var 1))) (Abs (TVar 0) (Var 0)))⟩

theorem missWitness_spec :
    Valid missWitness ∧ member missWitness = false ∧ argsClosed missWitness.t = false ∧
      ¬ P missWitness ∧ Sb_shift_var_all.pstep missWitness.t ≠ Sf.pstep missWitness.t := by
  unfold Valid P Etna.Holds; decide

theorem fsWitness_not_argsClosed : argsClosed fsWitness.t = false := by decide

/-! ## Factoring: P reads the step through the base checker -/

/-- The property, as a function of the step result, with the base checker. -/
def stepOK (t : Term) (r : Option Term) : Prop :=
  Etna.Holds (match Sf.getTyp 40 .Empty t with
    | none => none
    | some ty => some (SpecLibSf.mtypeCheck r ty))

theorem P_iff_step (x : Input) : P x ↔ stepOK x.t (Sb_shift_var_all.pstep x.t) := by
  unfold P stepOK SpecSb_shift_var_all.prop_SinglePreserve SpecLibSb_shift_var_all.mtypeCheck
  rw [getTyp_eq, typeCheck_eq]
  simp only [SpecLibSf.mtypeCheck, SpecLib.mtypeCheck]
  rfl

theorem Pf_iff_step (x : Input) : Pf x ↔ stepOK x.t (Sf.pstep x.t) := Iff.rfl

/-- On `argsClosed` inputs P and Pf agree. -/
theorem P_iff_Pf_of_argsClosed (x : Input) (h : argsClosed x.t = true) : P x ↔ Pf x := by
  rw [P_iff_step, Pf_iff_step, (fs_of_argsClosed x h).1]

end SystemF.Claims.shift_var_all
