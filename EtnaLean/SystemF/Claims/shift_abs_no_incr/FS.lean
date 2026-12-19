import EtnaLean.SystemF.Claims.shift_abs_no_incr.Pred
import EtnaLean.SystemF.Claims.shift_abs_no_incr.Bridge
import EtnaLean.SystemF.Lib.Subst
/-!
# SystemF/shift_abs_no_incr: fix soundness and its quantification

* **FS-checker** holds for every input: the checker never calls `shift`, so
  `Sb.getTyp = Sf.getTyp` (`Bridge.getTyp_eq`). It is trivial and says nothing about b.
* **FS-step** is refuted by a 6-node non-member (`fsStepWitness`), on which P still holds (a
  collateral change: the two reducts differ but both type-check).
* **Footprint (sufficient, pure input condition)**: `argsAbsClosed t`, "the argument of every
  λ-redex of `t` uses no variable bound by an `Abs` inside it". Under it the two steps agree
  (`pstep_eq_of_argsAbsClosed`), b's members all violate it (`argsAbsClosed_false_of_member`), and
  it is not exact (`notExactWitness`: violates it, steps agree).
* **Factoring**: P and Pf read the output through the same checker, so they differ only through
  `pstep` (`P_iff`, `Pf_iff`); there are no reduct-side checker differences.
-/

namespace SystemF.Claims.shift_abs_no_incr.FS
open SystemF Typ Term Env

/-! ## FS-checker: trivially true -/

theorem fs_checker (x : Input) :
    Sb_shift_abs_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t := by
  rw [Bridge.getTyp_eq]

/-! ## FS-step: refuted -/

/-- `(λa:⊤. λb:⊤. a) (λz:⊤. z)`: the buggy step yields `λb:⊤. λz:⊤. b`, the base step
`λb:⊤. λz:⊤. z`. -/
def fsStepWitness : Input := ⟨App (Abs Top (Abs Top (Var 1))) (Abs Top (Var 0))⟩

theorem fsStepWitness_refutes :
    Valid fsStepWitness ∧ member fsStepWitness = false ∧
      Sb_shift_abs_no_incr.pstep fsStepWitness.t ≠ Sf.pstep fsStepWitness.t := by
  unfold Valid
  decide

/-- The FS-step difference on `fsStepWitness` is invisible to P (collateral change). -/
theorem fsStepWitness_P : P fsStepWitness ∧ Pf fsStepWitness := by
  unfold P Pf Etna.Holds
  decide

/-! ## Factoring: P reads the output only through `pstep` and the shared checker -/

/-- The verdict of `SinglePreserve` on input `t` given its reduct `r` (checker of the base code). -/
def verdict (t : Term) (r : Option Term) : Option Bool :=
  match Impl.getTyp 40 .Empty t with
  | none => none
  | some ty =>
    some (match r with
      | some t' => Impl.typeCheck .Empty t' ty
      | none => true)

theorem P_iff (x : Input) : P x ↔ Etna.Holds (verdict x.t (Sb_shift_abs_no_incr.pstep x.t)) := by
  unfold P verdict SpecSb_shift_abs_no_incr.prop_SinglePreserve
    SpecLibSb_shift_abs_no_incr.mtypeCheck
  rw [Bridge.getTyp_eq, Bridge.typeCheck_eq]
  exact Iff.rfl

theorem Pf_iff (x : Input) : Pf x ↔ Etna.Holds (verdict x.t (Sf.pstep x.t)) := by
  unfold Pf verdict SpecSf.prop_SinglePreserve SpecLib.mtypeCheck
  exact Iff.rfl

/-! ## A sufficient footprint -/

/-- No term variable bound by an `Abs` inside `t` occurs in `t` (`d`: the `Abs` binders inside the
term already passed). -/
def absClosedAt : Nat → Term → Bool
  | d, Var y => decide (d ≤ y)
  | d, Abs _ b => absClosedAt (d + 1) b
  | d, App f a => absClosedAt d f && absClosedAt d a
  | d, TAbs _ b => absClosedAt d b
  | d, TApp f _ => absClosedAt d f

/-- The argument of every λ-redex of the term is `absClosedAt 0`. -/
def argsAbsClosed : Term → Bool
  | Var _ => true
  | Abs _ b => argsAbsClosed b
  | App (Abs _ b) a => absClosedAt 0 a && argsAbsClosed b && argsAbsClosed a
  | App f a => argsAbsClosed f && argsAbsClosed a
  | TAbs _ b => argsAbsClosed b
  | TApp f _ => argsAbsClosed f

/-- On a term whose `Abs`-bound variables are unused, the buggy `shift 0` is the base `shift`. -/
theorem shift_eq_of_absClosedAt {t : Term} :
    ∀ {d : Nat}, absClosedAt d t = true → Sb_shift_abs_no_incr.shift 0 t = Impl.shift (d : Int) t := by
  induction t with
  | Var y =>
    intro d h
    simp only [absClosedAt, decide_eq_true_eq] at h
    rw [Lib.shift_var]
    simp only [Sb_shift_abs_no_incr.shift, Int.toNat_zero, Nat.zero_le, ite_true, h, Nat.add_comm]
  | Abs B b ih =>
    intro d h
    rw [Lib.shift_abs]
    simp only [Sb_shift_abs_no_incr.shift]
    rw [ih h]
  | App f a ihf iha =>
    intro d h
    simp only [absClosedAt, Bool.and_eq_true] at h
    simp only [Sb_shift_abs_no_incr.shift, Impl.shift, ihf h.1, iha h.2]
  | TAbs B b ih =>
    intro d h
    simp only [Sb_shift_abs_no_incr.shift, Impl.shift, ih h]
  | TApp f T ih =>
    intro d h
    simp only [Sb_shift_abs_no_incr.shift, Impl.shift, ih h]

theorem absClosedAt_shift {t : Term} :
    ∀ {d c : Nat}, absClosedAt d t = true → absClosedAt d (Impl.shift (c : Int) t) = true := by
  induction t with
  | Var y =>
    intro d c h
    simp only [absClosedAt, decide_eq_true_eq] at h
    rw [Lib.shift_var]
    split <;> simp only [absClosedAt, decide_eq_true_eq] <;> omega
  | Abs B b ih => intro d c h; rw [Lib.shift_abs]; exact ih h
  | App f a ihf iha =>
    intro d c h
    simp only [absClosedAt, Bool.and_eq_true] at h
    simp only [Lib.shift_app, absClosedAt, ihf h.1, iha h.2, Bool.and_self]
  | TAbs B b ih => intro d c h; rw [Lib.shift_tabs]; exact ih h
  | TApp f T ih => intro d c h; rw [Lib.shift_tapp]; exact ih h

theorem absClosedAt_shiftTyp {t : Term} :
    ∀ {d m : Nat}, absClosedAt d (Impl.shiftTyp m t) = absClosedAt d t := by
  induction t with
  | Var y => intro d m; rfl
  | Abs B b ih => intro d m; simp only [Lib.shiftTyp_abs, absClosedAt, ih]
  | App f a ihf iha => intro d m; simp only [Lib.shiftTyp_app, absClosedAt, ihf, iha]
  | TAbs B b ih => intro d m; simp only [Lib.shiftTyp_tabs, absClosedAt, ih]
  | TApp f T ih => intro d m; simp only [Lib.shiftTyp_tapp, absClosedAt, ih]

theorem absClosedAt_substTyp {t : Term} :
    ∀ {d m : Nat} {T : Typ}, absClosedAt d (Impl.substTyp t m T) = absClosedAt d t := by
  induction t with
  | Var y => intro d m T; rfl
  | Abs B b ih => intro d m T; simp only [Impl.substTyp, absClosedAt, ih]
  | App f a ihf iha => intro d m T; simp only [Impl.substTyp, absClosedAt, ihf, iha]
  | TAbs B b ih => intro d m T; simp only [Impl.substTyp, absClosedAt, ih]
  | TApp f T' ih => intro d m T; simp only [Impl.substTyp, absClosedAt, ih]

/-- Substituting an `absClosedAt 0` term, the buggy `subst` is the base `subst`. -/
theorem subst_eq_of_absClosed {t : Term} :
    ∀ {x : Nat} {s : Term}, absClosedAt 0 s = true →
      Sb_shift_abs_no_incr.subst t x s = Impl.subst t x s := by
  induction t with
  | Var y => intro x s _; rfl
  | Abs B b ih =>
    intro x s hs
    simp only [Sb_shift_abs_no_incr.subst, Impl.subst]
    rw [shift_eq_of_absClosedAt hs, ih (absClosedAt_shift hs)]
    rfl
  | App f a ihf iha =>
    intro x s hs
    simp only [Sb_shift_abs_no_incr.subst, Impl.subst, ihf hs, iha hs]
  | TAbs B b ih =>
    intro x s hs
    simp only [Sb_shift_abs_no_incr.subst, Impl.subst, Bridge.shiftTyp_eq]
    rw [ih (by rw [absClosedAt_shiftTyp]; exact hs)]
  | TApp f T ih =>
    intro x s hs
    simp only [Sb_shift_abs_no_incr.subst, Impl.subst, ih hs]

/-- A substitution for a variable no term uses keeps `absClosedAt`. -/
theorem absClosedAt_subst {u : Term} :
    ∀ {d x : Nat} {s : Term}, absClosedAt (d + 1) u = true → x ≤ d →
      absClosedAt d (Impl.subst u x s) = true := by
  induction u with
  | Var y =>
    intro d x s h hx
    simp only [absClosedAt, decide_eq_true_eq] at h
    rw [Lib.subst_var, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    simp only [absClosedAt, decide_eq_true_eq]; omega
  | Abs B b ih =>
    intro d x s h hx
    rw [Lib.subst_abs]
    exact ih h (by omega)
  | App f a ihf iha =>
    intro d x s h hx
    simp only [absClosedAt, Bool.and_eq_true] at h
    simp only [Lib.subst_app, absClosedAt, ihf h.1 hx, iha h.2 hx, Bool.and_self]
  | TAbs B b ih => intro d x s h hx; rw [Lib.subst_tabs]; exact ih h hx
  | TApp f T ih => intro d x s h hx; rw [Lib.subst_tapp]; exact ih h hx

/-! ### The base step keeps `absClosedAt` -/

/-- The base step's result (unchanged if it does not step). -/
def stepOrF (t : Term) : Term := Impl.fromMaybe t (Impl.pstep t)

theorem stepOrF_abs (B : Typ) (w : Term) : stepOrF (Abs B w) = Abs B (stepOrF w) := by
  simp only [stepOrF, Impl.pstep]
  cases Impl.pstep w <;> rfl

theorem stepOrF_tabs (B : Typ) (w : Term) : stepOrF (TAbs B w) = TAbs B (stepOrF w) := by
  simp only [stepOrF, Impl.pstep]
  cases Impl.pstep w <;> rfl

theorem stepOrF_app {f a : Term} (hf : ∀ B b, f ≠ Abs B b) :
    stepOrF (App f a) = App (stepOrF f) (stepOrF a) := by
  simp only [stepOrF, Impl.pstep.eq_3 _ _ (fun B b h => hf B b h)]
  cases Impl.pstep f <;> cases Impl.pstep a <;> rfl

theorem stepOrF_tapp {f : Term} {T : Typ} (hf : ∀ B b, f ≠ TAbs B b) :
    stepOrF (TApp f T) = TApp (stepOrF f) T := by
  simp only [stepOrF, Impl.pstep.eq_6 _ _ (fun B b h => hf B b h)]
  cases Impl.pstep f <;> rfl

theorem absClosedAt_stepOrF : ∀ (d : Nat) (t : Term), absClosedAt d t = true →
    absClosedAt d (stepOrF t) = true
  | _, Var _, h => h
  | d, Abs B w, h => by
    rw [stepOrF_abs]; exact absClosedAt_stepOrF (d + 1) w h
  | d, App (Abs B b) a, h => by
    simp only [absClosedAt, Bool.and_eq_true] at h
    show absClosedAt d (Impl.subst (stepOrF b) 0 (stepOrF a)) = true
    exact absClosedAt_subst (absClosedAt_stepOrF (d + 1) b h.1) (Nat.zero_le d)
  | d, App (Var y) a, h => by
    simp only [absClosedAt, Bool.and_eq_true] at h
    rw [stepOrF_app (by intros; simp)]
    simp only [absClosedAt, Bool.and_eq_true]
    exact ⟨h.1, absClosedAt_stepOrF d a h.2⟩
  | d, App (App f1 f2) a, h => by
    simp only [absClosedAt, Bool.and_eq_true] at h
    rw [stepOrF_app (by intros; simp)]
    have h1 := absClosedAt_stepOrF d (App f1 f2) (by simp only [absClosedAt, h.1, Bool.and_self])
    simp only [absClosedAt, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1, absClosedAt_stepOrF d a h.2⟩
  | d, App (TAbs B b) a, h => by
    simp only [absClosedAt, Bool.and_eq_true] at h
    rw [stepOrF_app (by intros; simp)]
    simp only [absClosedAt, Bool.and_eq_true]
    exact ⟨absClosedAt_stepOrF d (TAbs B b) h.1, absClosedAt_stepOrF d a h.2⟩
  | d, App (TApp f1 T) a, h => by
    simp only [absClosedAt, Bool.and_eq_true] at h
    rw [stepOrF_app (by intros; simp)]
    simp only [absClosedAt, Bool.and_eq_true]
    exact ⟨absClosedAt_stepOrF d (TApp f1 T) h.1, absClosedAt_stepOrF d a h.2⟩
  | d, TAbs B w, h => by
    rw [stepOrF_tabs]; exact absClosedAt_stepOrF d w h
  | d, TApp (TAbs B b) T, h => by
    show absClosedAt d (Impl.substTyp (stepOrF b) 0 T) = true
    rw [absClosedAt_substTyp]
    exact absClosedAt_stepOrF d b h
  | d, TApp (Var y) T, h => h
  | d, TApp (Abs B b) T, h => by
    rw [stepOrF_tapp (by intros; simp)]; exact absClosedAt_stepOrF d (Abs B b) h
  | d, TApp (App f1 f2) T, h => by
    rw [stepOrF_tapp (by intros; simp)]; exact absClosedAt_stepOrF d (App f1 f2) h
  | d, TApp (TApp f1 T1) T, h => by
    rw [stepOrF_tapp (by intros; simp)]; exact absClosedAt_stepOrF d (TApp f1 T1) h

/-! ### Under the footprint the steps agree -/

theorem pstep_app_congr {f a : Term} (hf : ∀ B b, f ≠ Abs B b)
    (h1 : Sb_shift_abs_no_incr.pstep f = Impl.pstep f)
    (h2 : Sb_shift_abs_no_incr.pstep a = Impl.pstep a) :
    Sb_shift_abs_no_incr.pstep (App f a) = Impl.pstep (App f a) := by
  rw [Sb_shift_abs_no_incr.pstep.eq_3 _ _ (fun B b h => hf B b h),
    Impl.pstep.eq_3 _ _ (fun B b h => hf B b h), h1, h2, Bridge.fromMaybe_eq]
  cases Impl.pstep f <;> cases Impl.pstep a <;> rfl

theorem pstep_tapp_congr {f : Term} {T : Typ} (hf : ∀ B b, f ≠ TAbs B b)
    (h1 : Sb_shift_abs_no_incr.pstep f = Impl.pstep f) :
    Sb_shift_abs_no_incr.pstep (TApp f T) = Impl.pstep (TApp f T) := by
  rw [Sb_shift_abs_no_incr.pstep.eq_6 _ _ (fun B b h => hf B b h),
    Impl.pstep.eq_6 _ _ (fun B b h => hf B b h), h1]

theorem pstep_eq_of_argsAbsClosed : ∀ (t : Term), argsAbsClosed t = true →
    Sb_shift_abs_no_incr.pstep t = Impl.pstep t
  | Var _, _ => rfl
  | Abs B w, h => by
    simp only [argsAbsClosed] at h
    simp only [Sb_shift_abs_no_incr.pstep, Impl.pstep, pstep_eq_of_argsAbsClosed w h]
  | App (Abs B b) a, h => by
    simp only [argsAbsClosed, Bool.and_eq_true] at h
    obtain ⟨⟨ha0, hb⟩, ha⟩ := h
    simp only [Sb_shift_abs_no_incr.pstep, Impl.pstep, pstep_eq_of_argsAbsClosed b hb,
      pstep_eq_of_argsAbsClosed a ha, Bridge.fromMaybe_eq]
    have h0 : absClosedAt 0 (Impl.fromMaybe a (Impl.pstep a)) = true := absClosedAt_stepOrF 0 a ha0
    rw [subst_eq_of_absClosed h0]
  | App (Var y) a, h => by
    simp only [argsAbsClosed, Bool.and_eq_true] at h
    exact pstep_app_congr (by intro _ _ h; cases h) rfl (pstep_eq_of_argsAbsClosed a h.2)
  | App (App f1 f2) a, h => by
    simp only [argsAbsClosed, Bool.and_eq_true] at h
    exact pstep_app_congr (by intro _ _ h; cases h) (pstep_eq_of_argsAbsClosed _ h.1)
      (pstep_eq_of_argsAbsClosed a h.2)
  | App (TAbs B b) a, h => by
    simp only [argsAbsClosed, Bool.and_eq_true] at h
    exact pstep_app_congr (by intro _ _ h; cases h)
      (pstep_eq_of_argsAbsClosed (TAbs B b) (by simpa only [argsAbsClosed] using h.1))
      (pstep_eq_of_argsAbsClosed a h.2)
  | App (TApp f1 T) a, h => by
    simp only [argsAbsClosed, Bool.and_eq_true] at h
    exact pstep_app_congr (by intro _ _ h; cases h)
      (pstep_eq_of_argsAbsClosed (TApp f1 T) (by simpa only [argsAbsClosed] using h.1))
      (pstep_eq_of_argsAbsClosed a h.2)
  | TAbs B w, h => by
    simp only [argsAbsClosed] at h
    simp only [Sb_shift_abs_no_incr.pstep, Impl.pstep, pstep_eq_of_argsAbsClosed w h]
  | TApp (TAbs B b) T, h => by
    simp only [argsAbsClosed] at h
    simp only [Sb_shift_abs_no_incr.pstep, Impl.pstep, pstep_eq_of_argsAbsClosed b h,
      Bridge.fromMaybe_eq, Bridge.substTyp_eq]
  | TApp (Var y) T, _ => rfl
  | TApp (Abs B b) T, h => by
    simp only [argsAbsClosed] at h
    exact pstep_tapp_congr (by intro _ _ h; cases h)
      (pstep_eq_of_argsAbsClosed (Abs B b) (by simpa only [argsAbsClosed] using h))
  | TApp (App f1 f2) T, h => by
    exact pstep_tapp_congr (by intro _ _ h; cases h)
      (pstep_eq_of_argsAbsClosed (App f1 f2) (by simpa only [argsAbsClosed] using h))
  | TApp (TApp f1 T1) T, h => by
    exact pstep_tapp_congr (by intro _ _ h; cases h)
      (pstep_eq_of_argsAbsClosed (TApp f1 T1) (by simpa only [argsAbsClosed] using h))

/-- **FS restricted to the footprint**: on inputs whose λ-redex arguments use none of their own
`Abs`-bound variables, the buggy and the base code agree on both the step and the checker. -/
theorem fs_of_argsAbsClosed (x : Input) (_ : Valid x) (_ : member x = false)
    (hr : argsAbsClosed x.t = true) :
    Sb_shift_abs_no_incr.pstep x.t = Sf.pstep x.t ∧
      Sb_shift_abs_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  ⟨pstep_eq_of_argsAbsClosed x.t hr, fs_checker x⟩

/-! ### b lies outside the footprint -/

theorem absClosedAt_false_of_argUsesLocal {tapp : Bool} {t : Term} :
    ∀ {e : Env} {oks : List Bool}, argUsesLocal tapp e oks t = true →
      absClosedAt oks.length t = false := by
  induction t with
  | Var n => intro e oks h; simp [argUsesLocal] at h
  | Abs B w ih =>
    intro e oks h
    simp only [argUsesLocal] at h
    simpa [absClosedAt] using ih h
  | App f a ihf iha =>
    intro e oks h
    cases f with
    | Abs _ _ => simp [argUsesLocal] at h
    | Var y =>
      simp only [argUsesLocal, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨_, hb⟩ | h
      · simp only [boundWithUnusableOuter, Bool.and_eq_true, decide_eq_true_eq] at hb
        simp only [absClosedAt, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact Or.inl (by omega)
      · simp only [absClosedAt, iha h, Bool.and_false]
    | App f1 f2 =>
      simp only [argUsesLocal, Bool.or_eq_true] at h
      rcases h with h | h
      · simp only [absClosedAt] at ihf ⊢; simp only [ihf h, Bool.false_and]
      · simp only [absClosedAt, iha h, Bool.and_false]
    | TAbs B b =>
      simp only [argUsesLocal, Bool.or_eq_true] at h
      rcases h with h | h
      · simp only [absClosedAt] at ihf ⊢; simp only [ihf h, Bool.false_and]
      · simp only [absClosedAt, iha h, Bool.and_false]
    | TApp f1 T =>
      simp only [argUsesLocal, Bool.or_eq_true] at h
      rcases h with h | h
      · simp only [absClosedAt] at ihf ⊢; simp only [ihf h, Bool.false_and]
      · simp only [absClosedAt, iha h, Bool.and_false]
  | TAbs B w ih =>
    intro e oks h
    simp only [argUsesLocal] at h
    simpa [absClosedAt] using ih h
  | TApp f T ih =>
    intro e oks h
    cases f with
    | TAbs _ _ => simp [argUsesLocal] at h
    | Var y =>
      simp only [argUsesLocal, Bool.and_eq_true] at h
      simp only [boundWithUnusableOuter, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [absClosedAt, decide_eq_false_iff_not]
      omega
    | _ =>
      simp only [argUsesLocal] at h
      simpa [absClosedAt] using ih h

theorem argsAbsClosed_false_of_hasCapturingRedex : ∀ (e : Env) (t : Term),
    hasCapturingRedex e t = true → argsAbsClosed t = false
  | _, Var _, h => by simp [hasCapturingRedex] at h
  | e, Abs B w, h => by
    simp only [hasCapturingRedex] at h
    simp only [argsAbsClosed, argsAbsClosed_false_of_hasCapturingRedex _ w h]
  | e, App (Abs B body) a, h => by
    simp only [hasCapturingRedex, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [capturingRedex, Bool.or_eq_true, Bool.and_eq_true] at h
      have ha : argUsesLocal false e [] a = true ∨ argUsesLocal true e [] a = true := by
        rcases h with ⟨_, h⟩ | ⟨_, h⟩
        · exact Or.inl h
        · exact Or.inr h
      have h0 : absClosedAt 0 a = false := by
        rcases ha with ha | ha
        · exact absClosedAt_false_of_argUsesLocal ha
        · exact absClosedAt_false_of_argUsesLocal ha
      simp only [argsAbsClosed, h0, Bool.false_and]
    · simp only [argsAbsClosed, argsAbsClosed_false_of_hasCapturingRedex _ body h,
        Bool.and_false, Bool.false_and]
  | e, App (Var y) a, h => by
    simp only [hasCapturingRedex, Bool.false_or] at h
    simp only [argsAbsClosed, argsAbsClosed_false_of_hasCapturingRedex e a h, Bool.and_false]
  | e, App (App f1 f2) a, h => by
    simp only [hasCapturingRedex, Bool.or_eq_true] at h
    have : argsAbsClosed (App f1 f2) = false ∨ argsAbsClosed a = false := by
      rcases h with h | h
      · exact Or.inl (argsAbsClosed_false_of_hasCapturingRedex e (App f1 f2) h)
      · exact Or.inr (argsAbsClosed_false_of_hasCapturingRedex e a h)
    simp only [argsAbsClosed, Bool.and_eq_false_iff]; exact this
  | e, App (TAbs B b) a, h => by
    simp only [hasCapturingRedex, Bool.or_eq_true] at h
    have : argsAbsClosed (TAbs B b) = false ∨ argsAbsClosed a = false := by
      rcases h with h | h
      · exact Or.inl (argsAbsClosed_false_of_hasCapturingRedex e (TAbs B b) h)
      · exact Or.inr (argsAbsClosed_false_of_hasCapturingRedex e a h)
    simp only [argsAbsClosed, Bool.and_eq_false_iff] at this ⊢; exact this
  | e, App (TApp f1 T) a, h => by
    simp only [hasCapturingRedex, Bool.or_eq_true] at h
    have : argsAbsClosed (TApp f1 T) = false ∨ argsAbsClosed a = false := by
      rcases h with h | h
      · exact Or.inl (argsAbsClosed_false_of_hasCapturingRedex e (TApp f1 T) h)
      · exact Or.inr (argsAbsClosed_false_of_hasCapturingRedex e a h)
    simp only [argsAbsClosed, Bool.and_eq_false_iff] at this ⊢; exact this
  | e, TAbs B w, h => by
    simp only [hasCapturingRedex] at h
    simp only [argsAbsClosed, argsAbsClosed_false_of_hasCapturingRedex _ w h]
  | _, TApp (TAbs _ _) _, h => by simp [hasCapturingRedex] at h
  | e, TApp (Var y) T, h => by simp [hasCapturingRedex] at h
  | e, TApp (Abs B b) T, h => by
    simp only [hasCapturingRedex] at h
    exact argsAbsClosed_false_of_hasCapturingRedex e (Abs B b) h
  | e, TApp (App f1 f2) T, h => by
    simp only [hasCapturingRedex] at h
    exact argsAbsClosed_false_of_hasCapturingRedex e (App f1 f2) h
  | e, TApp (TApp f1 T1) T, h => by
    simp only [hasCapturingRedex] at h
    exact argsAbsClosed_false_of_hasCapturingRedex e (TApp f1 T1) h

/-- b ⊆ ¬r: every member of b violates the footprint. -/
theorem argsAbsClosed_false_of_member (x : Input) (h : member x = true) :
    argsAbsClosed x.t = false :=
  argsAbsClosed_false_of_hasCapturingRedex .Empty x.t h

/-! ### ¬r ∖ b, and the footprint is not exact -/

/-- In ¬r ∖ b, a collateral change: `fsStepWitness` violates the footprint, is not a member,
the steps differ, and P holds (`fsStepWitness_P`). -/
theorem fsStepWitness_outside_footprint : argsAbsClosed fsStepWitness.t = false := by decide

/-- In ¬r ∖ b, predicate incompleteness (OUTCOME gap (a)): `ΛX<:⊤. (λf:X→X. λb:⊤. f) (λz:X. z)`
is valid, not a member, violates the footprint, and fails P. -/
def gapWitness : Input :=
  ⟨TAbs Top (App (Abs (Arr (TVar 0) (TVar 0)) (Abs Top (Var 1))) (Abs (TVar 0) (Var 0)))⟩

theorem gapWitness_incomplete :
    Valid gapWitness ∧ member gapWitness = false ∧ argsAbsClosed gapWitness.t = false ∧
      ¬ P gapWitness := by
  unfold Valid P Etna.Holds
  decide

/-- The footprint is sufficient but not exact: `(λa:⊤. a) (λz:⊤. z)` violates it, yet the body
uses its variable under no binder and the steps agree. -/
def notExactWitness : Input := ⟨App (Abs Top (Var 0)) (Abs Top (Var 0))⟩

theorem notExactWitness_agrees :
    Valid notExactWitness ∧ argsAbsClosed notExactWitness.t = false ∧
      Sb_shift_abs_no_incr.pstep notExactWitness.t = Sf.pstep notExactWitness.t := by
  unfold Valid
  decide

end SystemF.Claims.shift_abs_no_incr.FS
