import EtnaLean.SystemF.Claims.tsubst_tvar_over_shift.Witnessed
/-!
# SystemF/tsubst_tvar_over_shift: exact type substitution for family-1 bodies

`Lib.Typed.substB` types a substituted term at a *subtype* of the substituted type. Family 1 needs
the type itself: the reduct's type must be the correct instantiation of the body's type `U`, so that
`not_sub_witnessed` applies. `typed_substB_exact` gives it for a body with no `TApp` whose
applications cannot promote through the substituted binder (`Mode1`, the four alternatives of
`instantiationBreaks`):

* no application at all;
* the binder is not mentioned in the body (`termMentionsBinder`), so no type in a promotion chain
  mentions it (`EnvAvoids`, `typed_avoids`);
* its bound is `Top` or a quantifier, so a chain through it never ends in an arrow;
* the substituted type is its bound, so a chain through it continues as it did.

`typed_det`: typing is deterministic.
-/

namespace SystemF.Claims.tsubst_tvar_over_shift
open SystemF Typ Term Env

/-! ## Avoiding the binder -/

theorem mentions_tshift {c k : Nat} (T : Typ) (h : c ≤ k) :
    typMentionsBinder (k + 1) (Impl.tshift c T) = typMentionsBinder k T := by
  induction T generalizing c k with
  | Top => rfl
  | TVar v =>
    rw [Lib.tshift_tvar]
    split <;> simp only [typMentionsBinder] <;>
      (apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega)
  | Arr a b iha ihb => simp only [Lib.tshift_arr, typMentionsBinder, iha h, ihb h]
  | All a b iha ihb =>
    simp only [Lib.tshift_all, typMentionsBinder, iha h, ihb (Nat.succ_le_succ h)]

theorem mentions_tshift_self (c : Nat) (T : Typ) : typMentionsBinder c (Impl.tshift c T) = false := by
  induction T generalizing c with
  | Top => rfl
  | TVar v =>
    rw [Lib.tshift_tvar]
    split <;> simp only [typMentionsBinder, beq_eq_false_iff_ne, ne_eq] <;> omega
  | Arr a b iha ihb => simp only [Lib.tshift_arr, typMentionsBinder, iha, ihb, Bool.or_self]
  | All a b iha ihb => simp only [Lib.tshift_all, typMentionsBinder, iha, ihb, Bool.or_self]

/-- No variable type, and no bound other than the binder's own, mentions binder `k`. -/
def EnvAvoids (e : Env) (k : Nat) : Prop :=
  (∀ x T, Impl.getVar e x = some T → typMentionsBinder k T = false) ∧
  (∀ x U, x ≠ k → Impl.getBound e x = some U → typMentionsBinder k U = false)

theorem EnvAvoids.init (e : Env) (B : Typ) : EnvAvoids (EBound e B) 0 := by
  constructor
  · intro x T h
    simp only [Lib.getVar_ebound, Option.map_eq_some_iff] at h
    obtain ⟨T', _, rfl⟩ := h
    exact mentions_tshift_self 0 T'
  · intro x U hx h
    obtain ⟨x, rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    simp only [Lib.getBound_ebound_succ, Option.map_eq_some_iff] at h
    obtain ⟨U', _, rfl⟩ := h
    exact mentions_tshift_self 0 U'

theorem EnvAvoids.evar {e : Env} {k : Nat} {T : Typ} (h : EnvAvoids e k)
    (hT : typMentionsBinder k T = false) : EnvAvoids (EVar e T) k := by
  constructor
  · intro x U hx
    cases x with
    | zero => simp only [Lib.getVar_evar_zero, Option.some.injEq] at hx; subst hx; exact hT
    | succ x => exact h.1 x U hx
  · intro x U hx hb
    exact h.2 x U hx hb

theorem EnvAvoids.ebound {e : Env} {k : Nat} {T : Typ} (h : EnvAvoids e k)
    (hT : typMentionsBinder k T = false) : EnvAvoids (EBound e T) (k + 1) := by
  constructor
  · intro x U hx
    simp only [Lib.getVar_ebound, Option.map_eq_some_iff] at hx
    obtain ⟨U', hU', rfl⟩ := hx
    rw [mentions_tshift _ (Nat.zero_le k)]
    exact h.1 x U' hU'
  · intro x U hx hb
    cases x with
    | zero =>
      simp only [Lib.getBound_ebound_zero, Option.some.injEq] at hb
      subst hb
      rw [mentions_tshift _ (Nat.zero_le k)]
      exact hT
    | succ x =>
      simp only [Lib.getBound_ebound_succ, Option.map_eq_some_iff] at hb
      obtain ⟨U', hU', rfl⟩ := hb
      rw [mentions_tshift _ (Nat.zero_le k)]
      exact h.2 x U' (by omega) hU'

theorem promote_avoids {e : Env} {S R : Typ} (h : Lib.Promote e S R) {k : Nat}
    (he : EnvAvoids e k) (hS : typMentionsBinder k S = false) : typMentionsBinder k R = false := by
  induction h with
  | @tvar x U T hb _ ih =>
    simp only [typMentionsBinder, beq_eq_false_iff_ne] at hS
    exact ih (he.2 x U hS hb)
  | other => exact hS

theorem typed_avoids {e : Env} {t : Term} {T : Typ} (h : Lib.Typed e t T) :
    ∀ {k : Nat}, noTApp t = true → termMentionsBinder k t = false → EnvAvoids e k →
      typMentionsBinder k T = false := by
  induction h with
  | var _ hx => intro k _ _ he; exact he.1 _ _ hx
  | abs _ ih =>
    intro k hn hm he
    simp only [noTApp] at hn
    simp only [termMentionsBinder, Bool.or_eq_false_iff] at hm
    simp only [typMentionsBinder, Bool.or_eq_false_iff]
    exact ⟨hm.1, ih hn hm.2 (he.evar hm.1)⟩
  | app _ hp _ _ ih1 _ =>
    intro k hn hm he
    simp only [noTApp, Bool.and_eq_true] at hn
    simp only [termMentionsBinder, Bool.or_eq_false_iff] at hm
    have := promote_avoids hp he (ih1 hn.1 hm.1 he)
    simp only [typMentionsBinder, Bool.or_eq_false_iff] at this
    exact this.2
  | tabs _ ih =>
    intro k hn hm he
    simp only [noTApp] at hn
    simp only [termMentionsBinder, Bool.or_eq_false_iff] at hm
    simp only [typMentionsBinder, Bool.or_eq_false_iff]
    exact ⟨hm.1, ih hn hm.2 (he.ebound hm.1)⟩
  | tapp => intro k hn; simp [noTApp] at hn

/-! ## Exact promotion under substitution -/

theorem promote_other_tsubst {e' e : Env} {S : Typ} {k : Nat} {P : Typ} (hs : Lib.SubstB k P e' e)
    (hS : ∀ x, S ≠ TVar x) (he : Impl.wfEnv e' = true) (hw : Impl.wfTyp e' S = true) :
    Lib.Promote e (Impl.tsubst S k P) (Impl.tsubst S k P) :=
  Lib.Promote.other (nonVar_tsubst hS k P).1 (hs.wfEnv_of he) (hs.wfTyp hw)

/-- A promotion chain that avoids the binder commutes with the substitution. -/
theorem promote_substB_avoid {e' : Env} {S R : Typ} (h : Lib.Promote e' S R) {k : Nat} {P : Typ}
    {e : Env} (hs : Lib.SubstB k P e' e) (he : EnvAvoids e' k)
    (hS : typMentionsBinder k S = false) :
    Lib.Promote e (Impl.tsubst S k P) (Impl.tsubst R k P) := by
  induction h with
  | @tvar x U T hb _ ih =>
    simp only [typMentionsBinder, beq_eq_false_iff_ne] at hS
    obtain ⟨y, hy, hb'⟩ := hs.getBound_ne hS
    rw [hy]
    exact Lib.Promote.tvar (by rw [hb', hb]; rfl) (ih (he.2 x U hS hb))
  | other hS' he' hw => exact promote_other_tsubst hs hS' he' hw

/-- A promotion chain commutes with the substitution if, where it reaches the binder `k`, the
substituted type promotes as the binder's bound does. -/
theorem promote_substB_hit {e' : Env} {S R : Typ} (h : Lib.Promote e' S R) {k : Nat} {P : Typ}
    {e : Env} (hs : Lib.SubstB k P e' e)
    (hk : ∀ U, Impl.getBound e' k = some U → Lib.Promote e' U R →
      Lib.Promote e (Impl.tsubst U k P) (Impl.tsubst R k P) → Lib.Promote e P (Impl.tsubst R k P)) :
    Lib.Promote e (Impl.tsubst S k P) (Impl.tsubst R k P) := by
  induction h with
  | @tvar x U T hb hp ih =>
    by_cases hx : x = k
    · subst hx
      have : Impl.tsubst (TVar x) x P = P := by simp [Impl.tsubst]
      rw [this]
      exact hk U hb hp (ih hk)
    · obtain ⟨y, hy, hb'⟩ := hs.getBound_ne hx
      rw [hy]
      exact Lib.Promote.tvar (by rw [hb', hb]; rfl) (ih hk)
  | other hS' he' hw => exact promote_other_tsubst hs hS' he' hw

/-! ## Exact type substitution -/

/-- The bound is `Top` or a quantifier. -/
theorem noArrowBound_tshift {Q : Typ} (h : noArrowBound Q = true) (c : Nat) :
    noArrowBound (Impl.tshift c Q) = true := by
  cases Q <;> simp_all [noArrowBound, Impl.tshift]

/-- Why the applications of the body cannot promote through binder `k` (`instantiationBreaks`). -/
def Mode1 (t : Term) (e' : Env) (k : Nat) (P : Typ) : Prop :=
  hasApp t = false ∨
  (termMentionsBinder k t = false ∧ EnvAvoids e' k) ∨
  (∃ Q, Impl.getBound e' k = some Q ∧ noArrowBound Q = true) ∨
  (∃ Q, Impl.getBound e' k = some Q ∧ Impl.tsubst Q k P = P)

theorem Mode1.abs {T : Typ} {t : Term} {e' : Env} {k : Nat} {P : Typ} (h : Mode1 (Abs T t) e' k P) :
    Mode1 t (EVar e' T) k P := by
  rcases h with h | ⟨h, he⟩ | h | h
  · exact Or.inl (by simpa [hasApp] using h)
  · simp only [termMentionsBinder, Bool.or_eq_false_iff] at h
    exact Or.inr (Or.inl ⟨h.2, he.evar h.1⟩)
  · exact Or.inr (Or.inr (Or.inl (by simpa using h)))
  · exact Or.inr (Or.inr (Or.inr (by simpa using h)))

theorem Mode1.tabs {T : Typ} {t : Term} {e' : Env} {k : Nat} {P : Typ} (h : Mode1 (TAbs T t) e' k P) :
    Mode1 t (EBound e' T) (k + 1) (Impl.tshift 0 P) := by
  rcases h with h | ⟨h, he⟩ | ⟨Q, hQ, hn⟩ | ⟨Q, hQ, hP⟩
  · exact Or.inl (by simpa [hasApp] using h)
  · simp only [termMentionsBinder, Bool.or_eq_false_iff] at h
    exact Or.inr (Or.inl ⟨h.2, he.ebound h.1⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨Impl.tshift 0 Q, ?_, noArrowBound_tshift hn 0⟩))
    simp [hQ]
  · refine Or.inr (Or.inr (Or.inr ⟨Impl.tshift 0 Q, by simp [hQ], ?_⟩))
    rw [Lib.tsubst_tshift_zero, hP]

theorem Mode1.app_left {t1 t2 : Term} {e' : Env} {k : Nat} {P : Typ}
    (h : Mode1 (App t1 t2) e' k P) : Mode1 t1 e' k P ∧ Mode1 t2 e' k P := by
  rcases h with h | ⟨h, he⟩ | h | h
  · simp [hasApp] at h
  · simp only [termMentionsBinder, Bool.or_eq_false_iff] at h
    exact ⟨Or.inr (Or.inl ⟨h.1, he⟩), Or.inr (Or.inl ⟨h.2, he⟩)⟩
  · exact ⟨Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inl h))⟩
  · exact ⟨Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inr (Or.inr h))⟩

/-- Substituting into a family-1 body gives exactly the substituted type. -/
theorem typed_substB_exact {e' : Env} {t : Term} {T : Typ} (h : Lib.Typed e' t T) :
    ∀ {k : Nat} {P : Typ} {e : Env}, noTApp t = true → Lib.SubstB k P e' e → Mode1 t e' k P →
      Lib.Typed e (Impl.substTyp t k P) (Impl.tsubst T k P) := by
  induction h with
  | @var e' x T he hx =>
    intro k P e _ hs _
    exact Lib.Typed.var (hs.wfEnv_of he) (by rw [hs.getVar, hx]; rfl)
  | @abs e' T1 T2 t _ ih =>
    intro k P e hn hs hm
    simp only [noTApp] at hn
    exact Lib.Typed.abs (ih hn (Lib.SubstB.var T1 hs) hm.abs)
  | @app e' t1 t2 T1 T11 T12 T2 h1 hp _ hs2 ih1 ih2 =>
    intro k P e hn hs hm
    simp only [noTApp, Bool.and_eq_true] at hn
    have hm' := hm.app_left
    have hp' : Lib.Promote e (Impl.tsubst T1 k P) (Impl.tsubst (Arr T11 T12) k P) := by
      rcases hm with hm | ⟨hmb, he⟩ | ⟨Q, hQ, hQn⟩ | ⟨Q, hQ, hQP⟩
      · simp [hasApp] at hm
      · simp only [termMentionsBinder, Bool.or_eq_false_iff] at hmb
        exact promote_substB_avoid hp hs he (typed_avoids h1 hn.1 hmb.1 he)
      · refine promote_substB_hit hp hs fun U hU hpU _ => ?_
        rw [hQ] at hU; cases hU
        cases hpU with
        | tvar => simp [noArrowBound] at hQn
        | other => simp [noArrowBound] at hQn
      · refine promote_substB_hit hp hs fun U hU _ hpU' => ?_
        rw [hQ] at hU; cases hU
        rw [hQP] at hpU'; exact hpU'
    exact Lib.Typed.app (ih1 hn.1 hs hm'.1) hp' (ih2 hn.2 hs hm'.2) (hs2.substB hs)
  | @tabs e' T1 T2 t _ ih =>
    intro k P e hn hs hm
    simp only [noTApp] at hn
    rw [Lib.substTyp_tabs, Lib.tsubst_all]
    exact Lib.Typed.tabs (ih hn (Lib.SubstB.bound T1 hs) hm.tabs)
  | tapp => intro k P e hn; simp [noTApp] at hn

/-! ## Determinism -/

theorem promote_det {e : Env} {S R1 R2 : Typ} (h1 : Lib.Promote e S R1) (h2 : Lib.Promote e S R2) :
    R1 = R2 := by
  induction h1 generalizing R2 with
  | tvar hb _ ih =>
    cases h2 with
    | tvar hb' hp' => rw [hb] at hb'; cases hb'; exact ih hp'
    | other hS => exact absurd rfl (hS _)
  | other hS =>
    cases h2 with
    | tvar => exact absurd rfl (hS _)
    | other => rfl

theorem typed_det {e : Env} {t : Term} {T1 T2 : Typ} (h1 : Lib.Typed e t T1) (h2 : Lib.Typed e t T2) :
    T1 = T2 := by
  induction h1 generalizing T2 with
  | var _ hx => cases h2 with | var _ hx' => rw [hx] at hx'; cases hx'; rfl
  | abs _ ih => cases h2 with | abs h => rw [ih h]
  | app _ hp _ _ ih1 _ =>
    cases h2 with
    | app h1' hp' _ _ =>
      rw [← ih1 h1'] at hp'
      cases promote_det hp hp'; rfl
  | tabs _ ih => cases h2 with | tabs h => rw [ih h]
  | tapp _ hp _ ih =>
    cases h2 with
    | tapp h1' hp' _ =>
      rw [← ih h1'] at hp'
      cases promote_det hp hp'; rfl

end SystemF.Claims.tsubst_tvar_over_shift
