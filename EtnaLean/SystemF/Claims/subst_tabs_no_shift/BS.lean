import EtnaLean.SystemF.Claims.subst_tabs_no_shift.Pred
/-!
# SystemF/subst_tabs_no_shift: bug soundness (`member x → ¬ P x`)

Everything here is about the buggy code `SystemF.Sb_subst_tabs_no_shift` (its `pstep` and its type
checker) and uses only its definitions; no `Lib` theorem is used.

The argument (the blind author's, made precise):

* **Free-variable bound** `fvGe m d T`: every type variable of `T` that is free at binder depth `d`
  points at least `m` binders outside. `getBound e y` always has `fvGe (y+1) 0` (it is shifted
  `y+1` times), so following bounds from a type with `fvGe m 0` never reaches `TVar i` with `i < m`:
  `subCheck f e S (TVar i) = false` at every fuel (`subCheck_tvar_false`).
* **The redex.** In `App (Abs A body) arg` with `body` a binder chain returning its parameter from
  under `k > i` type binders and `arg = Abs (TVar i) _` (`A = Arr A1 _`) or `TAbs (TVar i) _`
  (`A = All A1 _`), the buggy `subst` puts `arg` under the chain's type binders unshifted, so the
  reduct is `chain(arg')` with `arg'` still headed by `TVar i`, while the input's type is
  `chain(tshift⁰ᵏ A)` and `tshift⁰ᵏ A1` has `fvGe k 0` (`chain_subst_typed`).
* **The spine.** `Abs` / `TAbs` wrappers add a binder on both sides; a `TApp (TAbs _ ·) U` wrapper
  applies `substTyp · 0 U` to the reduct and `tsubst · 0 U` to the type, which map the binder list
  in the same way and act at the leaf with a cutoff `≥ k`, so they fix `TVar i` and keep the bound
  (`Inv_subst`).
* **The verdict.** The reduct is `wrapTm D (binderTm b (TVar i) s)`, so if it has a type at all, the
  type is `wrapTy D (binderTy b (TVar i) X)`, and the input type is `wrapTy D (binderTy b W1 W2)`
  with `fvGe m 0 W1`, `i < m`. `subCheck` walks down the common binders and its last contravariant
  premise `subCheck W1 (TVar i)` is false, so `typeCheck` (at any fuel) is false.
-/

namespace SystemF.Claims.subst_tabs_no_shift.BS
open SystemF Typ Term Env SystemF.Sb_subst_tabs_no_shift SystemF.SpecLibSb_subst_tabs_no_shift

/-! ## Free type variables bounded from below -/

/-- Every type variable of `T` that is free at binder depth `d` is `≥ m` once the `d` binders are
removed (`y < d` is bound, else `y - d ≥ m`). -/
def fvGe (m d : Nat) : Typ → Bool
  | Top => true
  | TVar y => decide (y < d) || decide (m + d ≤ y)
  | Arr a b => fvGe m d a && fvGe m d b
  | All a b => fvGe m d a && fvGe m (d + 1) b

theorem fvGe_zero (d : Nat) (T : Typ) : fvGe 0 d T = true := by
  induction T generalizing d with
  | Top => rfl
  | TVar y => simp [fvGe]; omega
  | Arr a b iha ihb => simp [fvGe, iha, ihb]
  | All a b iha ihb => simp [fvGe, iha, ihb]

theorem fvGe_mono {m m' : Nat} (hm : m' ≤ m) {T : Typ} {d : Nat} (h : fvGe m d T = true) :
    fvGe m' d T = true := by
  induction T generalizing d with
  | Top => rfl
  | TVar y => simp [fvGe] at h ⊢; omega
  | Arr a b iha ihb => simp [fvGe] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | All a b iha ihb => simp [fvGe] at h ⊢; exact ⟨iha h.1, ihb h.2⟩

theorem fvGe_tshift {m : Nat} {T : Typ} {d : Nat} (h : fvGe m d T = true) :
    fvGe (m + 1) d (tshift d T) = true := by
  induction T generalizing d with
  | Top => rfl
  | TVar y => by_cases hy : d ≤ y <;> simp [tshift, fvGe, hy] at h ⊢ <;> omega
  | Arr a b iha ihb => simp [fvGe, tshift] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | All a b iha ihb =>
    simp only [fvGe, tshift, Bool.and_eq_true] at h ⊢
    rw [Nat.add_comm 1 d]
    exact ⟨iha h.1, ihb h.2⟩

theorem fvGe_lift {m d : Nat} {U : Typ} {e : Nat} (h : fvGe (m + d) e U = true) :
    fvGe m (d + e) U = true := by
  induction U generalizing e with
  | Top => rfl
  | TVar y => simp [fvGe] at h ⊢; omega
  | Arr a b iha ihb => simp [fvGe] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | All a b iha ihb => simp [fvGe] at h ⊢; exact ⟨iha h.1, ihb h.2⟩

/-- Substituting at a cutoff `c ≥ m + d` a type whose free variables are `≥ m + d` keeps the
bound. -/
theorem fvGe_tsubst {m : Nat} {W : Typ} {d c : Nat} {U : Typ} (hW : fvGe m d W = true)
    (hc : m + d ≤ c) (hU : fvGe (m + d) 0 U = true) : fvGe m d (tsubst W c U) = true := by
  induction W generalizing d c U with
  | Top => rfl
  | TVar y =>
    simp only [fvGe] at hW
    by_cases h1 : y < c
    · simp [tsubst, h1, fvGe] at hW ⊢; omega
    · by_cases h2 : y = c
      · subst h2; simp only [tsubst, h1, ite_false, ite_true]
        have := fvGe_lift (m := m) (d := d) (e := 0) hU
        simpa using this
      · simp [tsubst, h1, h2, fvGe] at hW ⊢; omega
  | Arr a b iha ihb =>
    simp only [fvGe, tsubst, Bool.and_eq_true] at hW ⊢
    exact ⟨iha hW.1 hc hU, ihb hW.2 hc hU⟩
  | All a b iha ihb =>
    simp only [fvGe, tsubst, Bool.and_eq_true] at hW ⊢
    exact ⟨iha hW.1 hc hU, ihb hW.2 (by omega) (fvGe_tshift hU)⟩

/-- `getBound e y` is shifted `y + 1` times. -/
theorem getBound_fvGe : ∀ {e : Env} {y : Nat} {B : Typ}, getBound e y = some B →
    fvGe (y + 1) 0 B = true
  | .Empty, _, _, h => by simp [getBound] at h
  | EVar e _, y, B, h => by
    simp only [getBound] at h
    exact getBound_fvGe h
  | EBound e ty, y, B, h => by
    by_cases hy : y = 0
    · subst hy
      simp only [getBound, ite_true, Option.some.injEq] at h
      subst h
      exact fvGe_tshift (fvGe_zero 0 ty)
    · cases hb : getBound e (y - 1) with
      | none => simp [getBound, hy, hb] at h
      | some B0 =>
        simp only [getBound, hy, ite_false, hb, Option.some.injEq] at h
        subst h
        have := fvGe_tshift (getBound_fvGe hb)
        rwa [show y - 1 + 1 = y by omega] at this

/-- The key lemma: a type whose free variables are all `≥ m` is never a subtype of `TVar i` with
`i < m`, whatever the fuel and the environment. -/
theorem subCheck_tvar_false {m i : Nat} (hi : i < m) :
    ∀ (f : Nat) {e : Env} {S : Typ}, fvGe m 0 S = true → subCheck f e S (TVar i) = false
  | 0, _, _, _ => by simp [subCheck]
  | f + 1, e, S, hS => by
    cases S with
    | Top => rfl
    | TVar x =>
      simp [fvGe] at hS
      rw [subCheck.eq_3 _ _ _ _ (by simp)]
      split
      · rename_i hx; simp at hx; omega
      · cases hb : getBound e x with
        | none => rfl
        | some B => exact subCheck_tvar_false hi f (fvGe_mono (by omega) (getBound_fvGe hb))
    | Arr _ _ => rfl
    | All _ _ => rfl

/-! ## Binder lists -/

/-- `true`: a type binder (`TAbs` / `All`); `false`: a term binder (`Abs` / `Arr`). -/
def binderTm : Bool → Typ → Term → Term
  | true, C, s => TAbs C s
  | false, C, s => Abs C s

def binderTy : Bool → Typ → Typ → Typ
  | true, C, T => All C T
  | false, C, T => Arr C T

def wrapTm : List (Bool × Typ) → Term → Term
  | [], s => s
  | (b, C) :: D, s => binderTm b C (wrapTm D s)

def wrapTy : List (Bool × Typ) → Typ → Typ
  | [], T => T
  | (b, C) :: D, T => binderTy b C (wrapTy D T)

def tabsCount : List (Bool × Typ) → Nat
  | [] => 0
  | (true, _) :: D => tabsCount D + 1
  | (false, _) :: D => tabsCount D

/-- The binder list after `substTyp · c U` / `tsubst · c U` (both act on annotations alike). -/
def substBinders : List (Bool × Typ) → Nat → Typ → List (Bool × Typ)
  | [], _, _ => []
  | (true, C) :: D, c, U => (true, tsubst C c U) :: substBinders D (1 + c) (tshift 0 U)
  | (false, C) :: D, c, U => (false, tsubst C c U) :: substBinders D c U

theorem tabsCount_substBinders : ∀ (D : List (Bool × Typ)) (c : Nat) (U : Typ),
    tabsCount (substBinders D c U) = tabsCount D
  | [], _, _ => rfl
  | (true, _) :: D, c, U => by simp [substBinders, tabsCount, tabsCount_substBinders D]
  | (false, _) :: D, c, U => by simp [substBinders, tabsCount, tabsCount_substBinders D]

/-- `substTyp` on a wrapped term and `tsubst` on a wrapped type map the binders alike and reach
the leaf at the same cutoff `c' ≥ c + tabsCount D`, with a substituted type shifted once per type
binder. -/
theorem subst_wrap : ∀ (D : List (Bool × Typ)) (c : Nat) (U : Typ) (s : Term) (T : Typ) (n : Nat),
    fvGe n 0 U = true → ∃ c' U', c + tabsCount D ≤ c' ∧ fvGe (n + tabsCount D) 0 U' = true ∧
      substTyp (wrapTm D s) c U = wrapTm (substBinders D c U) (substTyp s c' U') ∧
      tsubst (wrapTy D T) c U = wrapTy (substBinders D c U) (tsubst T c' U')
  | [], c, U, _, _, _, hU => ⟨c, U, by simp [tabsCount], by simpa [tabsCount] using hU, rfl, rfl⟩
  | (true, C) :: D, c, U, s, T, n, hU => by
    obtain ⟨c', U', hc, hU', e1, e2⟩ := subst_wrap D (1 + c) (tshift 0 U) s T (n + 1) (fvGe_tshift hU)
    refine ⟨c', U', by simp [tabsCount]; omega, ?_, ?_, ?_⟩
    · simp only [tabsCount]; rwa [show n + (tabsCount D + 1) = n + 1 + tabsCount D by omega]
    · simp [wrapTm, binderTm, substTyp, substBinders, e1]
    · simp [wrapTy, binderTy, tsubst, substBinders, e2]
  | (false, C) :: D, c, U, s, T, n, hU => by
    obtain ⟨c', U', hc, hU', e1, e2⟩ := subst_wrap D c U s T n hU
    exact ⟨c', U', by simpa [tabsCount] using hc, by simpa [tabsCount] using hU',
      by simp [wrapTm, binderTm, substTyp, substBinders, e1],
      by simp [wrapTy, binderTy, tsubst, substBinders, e2]⟩

/-! ## The invariant between the reduct and the input's type -/

/-- The reduct is `D` binders around a binder annotated `TVar i`, and the input's type is the same
`D` binders around a binder of the same kind whose annotation has free variables `≥ m > i`, with
at least `m` type binders in `D`. -/
def Inv (t' : Term) (ty : Typ) : Prop :=
  ∃ (D : List (Bool × Typ)) (b : Bool) (i m : Nat) (s : Term) (W1 W2 : Typ),
    i < m ∧ m ≤ tabsCount D ∧ fvGe m 0 W1 = true ∧
    t' = wrapTm D (binderTm b (TVar i) s) ∧ ty = wrapTy D (binderTy b W1 W2)

theorem Inv_abs (T : Typ) {t' : Term} {ty : Typ} (h : Inv t' ty) : Inv (Abs T t') (Arr T ty) := by
  obtain ⟨D, b, i, m, s, W1, W2, hi, hm, hW, rfl, rfl⟩ := h
  exact ⟨(false, T) :: D, b, i, m, s, W1, W2, hi, by simpa [tabsCount] using hm, hW, rfl, rfl⟩

theorem Inv_tabs (T : Typ) {t' : Term} {ty : Typ} (h : Inv t' ty) : Inv (TAbs T t') (All T ty) := by
  obtain ⟨D, b, i, m, s, W1, W2, hi, hm, hW, rfl, rfl⟩ := h
  exact ⟨(true, T) :: D, b, i, m, s, W1, W2, hi, by simp [tabsCount]; omega, hW, rfl, rfl⟩

theorem Inv_subst {t' : Term} {ty : Typ} (c : Nat) (U : Typ) (h : Inv t' ty) :
    Inv (substTyp t' c U) (tsubst ty c U) := by
  obtain ⟨D, b, i, m, s, W1, W2, hi, hm, hW, rfl, rfl⟩ := h
  obtain ⟨c', U', hc, hU', e1, e2⟩ :=
    subst_wrap D c U (binderTm b (TVar i) s) (binderTy b W1 W2) 0 (fvGe_zero 0 U)
  have hic : i < c' := by omega
  have hW' : fvGe m 0 (tsubst W1 c' U') = true :=
    fvGe_tsubst hW (by omega) (fvGe_mono (by omega) hU')
  rw [e1, e2]
  cases b with
  | true =>
    exact ⟨substBinders D c U, true, i, m, substTyp s (1 + c') (tshift 0 U'), tsubst W1 c' U',
      tsubst W2 (1 + c') (tshift 0 U'), hi, by rw [tabsCount_substBinders]; exact hm, hW',
      by simp [binderTm, substTyp, tsubst, hic], by simp [binderTy, tsubst]⟩
  | false =>
    exact ⟨substBinders D c U, false, i, m, substTyp s c' U', tsubst W1 c' U', tsubst W2 c' U', hi,
      by rw [tabsCount_substBinders]; exact hm, hW',
      by simp [binderTm, substTyp, tsubst, hic], by simp [binderTy, tsubst]⟩

/-! ## Inversion of the checker -/

theorem getTyp_abs_inv {f : Nat} {e : Env} {C : Typ} {t : Term} {B : Typ}
    (h : getTyp f e (Abs C t) = some B) : ∃ B', getTyp f (EVar e C) t = some B' ∧ B = Arr C B' := by
  simp only [getTyp] at h
  split at h
  · rename_i B' hB'
    simp only [Option.some.injEq] at h
    exact ⟨B', hB', h.symm⟩
  · simp at h

theorem getTyp_tabs_inv {f : Nat} {e : Env} {C : Typ} {t : Term} {B : Typ}
    (h : getTyp f e (TAbs C t) = some B) :
    ∃ B', getTyp f (EBound e C) t = some B' ∧ B = All C B' := by
  simp only [getTyp] at h
  split at h
  · rename_i B' hB'
    simp only [Option.some.injEq] at h
    exact ⟨B', hB', h.symm⟩
  · simp at h

theorem getTyp_app_inv {f : Nat} {e : Env} {t1 t2 : Term} {ty : Typ}
    (h : getTyp f e (App t1 t2) = some ty) :
    ∃ T1 T11, getTyp f e t1 = some T1 ∧ promoteTVar f e T1 = some (Arr T11 ty) := by
  simp only [getTyp] at h
  split at h
  · simp at h
  · rename_i T1 h1
    split at h
    · rename_i T11 T12 hp
      split at h
      · split at h
        · simp only [Option.some.injEq] at h
          subst h
          exact ⟨T1, T11, h1, hp⟩
        · simp at h
      · simp at h
    · simp at h

theorem getTyp_tapp_inv {f : Nat} {e : Env} {t1 : Term} {U ty : Typ}
    (h : getTyp f e (TApp t1 U) = some ty) :
    ∃ T1 T11 T12, getTyp f e t1 = some T1 ∧ promoteTVar f e T1 = some (All T11 T12) ∧
      ty = tsubst T12 0 U := by
  simp only [getTyp] at h
  split at h
  · rename_i T1 h1
    split at h
    · rename_i T11 T12 hp
      split at h
      · simp only [Option.some.injEq] at h
        exact ⟨T1, T11, T12, h1, hp, h.symm⟩
      · simp at h
    · simp at h
  · simp at h

theorem promoteTVar_arr {f : Nat} {e : Env} {A B R : Typ} (h : promoteTVar f e (Arr A B) = some R) :
    R = Arr A B := by
  cases f with
  | zero => simp [promoteTVar] at h
  | succ f =>
    rw [promoteTVar.eq_3 _ _ _ (by simp) (fun _ _ _ h => by cases h)] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h; exact h.symm

theorem promoteTVar_all {f : Nat} {e : Env} {A B R : Typ} (h : promoteTVar f e (All A B) = some R) :
    R = All A B := by
  cases f with
  | zero => simp [promoteTVar] at h
  | succ f =>
    rw [promoteTVar.eq_3 _ _ _ (by simp) (fun _ _ _ h => by cases h)] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h; exact h.symm

/-- If a wrapped term has a type, the type is the same wrapper around the leaf's type. -/
theorem getTyp_wrapTm : ∀ (D : List (Bool × Typ)) {f : Nat} {e : Env} {s : Term} {ty' : Typ},
    getTyp f e (wrapTm D s) = some ty' → ∃ e' X, getTyp f e' s = some X ∧ ty' = wrapTy D X
  | [], _, e, _, ty', h => ⟨e, ty', h, rfl⟩
  | (true, C) :: D, _, _, _, _, h => by
    obtain ⟨B, hB, rfl⟩ := getTyp_tabs_inv h
    obtain ⟨e', X, hX, rfl⟩ := getTyp_wrapTm D hB
    exact ⟨e', X, hX, rfl⟩
  | (false, C) :: D, _, _, _, _, h => by
    obtain ⟨B, hB, rfl⟩ := getTyp_abs_inv h
    obtain ⟨e', X, hX, rfl⟩ := getTyp_wrapTm D hB
    exact ⟨e', X, hX, rfl⟩

theorem getTyp_binderTm {f : Nat} {e : Env} {b : Bool} {C : Typ} {s : Term} {X : Typ}
    (h : getTyp f e (binderTm b C s) = some X) : ∃ Y, X = binderTy b C Y := by
  cases b with
  | true => obtain ⟨Y, _, rfl⟩ := getTyp_tabs_inv h; exact ⟨Y, rfl⟩
  | false => obtain ⟨Y, _, rfl⟩ := getTyp_abs_inv h; exact ⟨Y, rfl⟩

/-! ## `subCheck` fails along common binders -/

theorem subCheck_wrapTy_false {X Y : Typ} (h : ∀ f e, subCheck f e X Y = false) :
    ∀ (D : List (Bool × Typ)) (f : Nat) (e : Env), subCheck f e (wrapTy D X) (wrapTy D Y) = false
  | [], f, e => h f e
  | (true, C) :: D, 0, e => by simp [subCheck]
  | (true, C) :: D, f + 1, e => by
    simp only [wrapTy, binderTy]
    rw [subCheck.eq_5, subCheck_wrapTy_false h D f (EBound e C), Bool.and_false]
  | (false, C) :: D, 0, e => by simp [subCheck]
  | (false, C) :: D, f + 1, e => by
    simp only [wrapTy, binderTy]
    rw [subCheck.eq_4, subCheck_wrapTy_false h D f e, Bool.and_false]

theorem subCheck_leaf_false {m i : Nat} {W1 : Typ} (hW : fvGe m 0 W1 = true) (hi : i < m)
    (b : Bool) (X W2 : Typ) :
    ∀ f e, subCheck f e (binderTy b (TVar i) X) (binderTy b W1 W2) = false
  | 0, e => by simp [subCheck]
  | f + 1, e => by
    cases b with
    | true =>
      simp only [binderTy]
      rw [subCheck.eq_5, subCheck_tvar_false hi f hW, Bool.false_and]
    | false =>
      simp only [binderTy]
      rw [subCheck.eq_4, subCheck_tvar_false hi f hW, Bool.false_and]

/-! ## The capturing redex -/

theorem pstep_chain {i : Nat} : ∀ (body : Term) (a tb : Nat), chainReturnsVar i body a tb = true →
    pstep body = none
  | Var _, _, _, _ => rfl
  | Abs C t, a, tb, h => by
    have := pstep_chain t (a + 1) tb (by simpa [chainReturnsVar] using h)
    simp [pstep, this]
  | TAbs C t, a, tb, h => by
    have := pstep_chain t a (tb + 1) (by simpa [chainReturnsVar] using h)
    simp [pstep, this]
  | App _ _, _, _, h => by simp [chainReturnsVar] at h
  | TApp _ _, _, _, h => by simp [chainReturnsVar] at h

theorem shift_binderTm (x : Int) (b : Bool) (C : Typ) (s : Term) :
    ∃ s', shift x (binderTm b C s) = binderTm b C s' := by
  cases b
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem tshift_binderTy (b : Bool) (V1 V2 : Typ) :
    ∃ V2', tshift 0 (binderTy b V1 V2) = binderTy b (tshift 0 V1) V2' := by
  cases b
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- Along the chain: the buggy `subst` reaches the returned variable with the argument unshifted
(still headed by `TVar i`), while the chain's type ends in the parameter type shifted once per type
binder. `a` / `tb` count the `Abs` / `TAbs` passed. -/
theorem chain_subst_typed {i f : Nat} {b : Bool} : ∀ (body : Term) (a tb : Nat) (e : Env) (B : Typ)
    (V1 V2 : Typ) (s : Term), chainReturnsVar i body a tb = true → getTyp f e body = some B →
    getVar e a = some (binderTy b V1 V2) → fvGe tb 0 V1 = true →
    ∃ (D : List (Bool × Typ)) (m : Nat) (s' : Term) (W1 W2 : Typ),
      i < m ∧ m ≤ tb + tabsCount D ∧ fvGe m 0 W1 = true ∧
      subst body a (binderTm b (TVar i) s) = wrapTm D (binderTm b (TVar i) s') ∧
      B = wrapTy D (binderTy b W1 W2)
  | Var j, a, tb, e, B, V1, V2, s, hc, ht, hv, hV => by
    simp only [chainReturnsVar, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨rfl, hi⟩ := hc
    simp only [getTyp] at ht
    split at ht
    · rw [hv, Option.some.injEq] at ht
      subst ht
      exact ⟨[], tb, s, V1, V2, hi, by simp [tabsCount], hV, by simp [subst, wrapTm], rfl⟩
    · simp at ht
  | Abs C t, a, tb, e, B, V1, V2, s, hc, ht, hv, hV => by
    obtain ⟨B', hB', rfl⟩ := getTyp_abs_inv ht
    obtain ⟨s1, hs1⟩ := shift_binderTm 0 b (TVar i) s
    have hv' : getVar (EVar e C) (a + 1) = some (binderTy b V1 V2) := by simpa [getVar] using hv
    obtain ⟨D, m, s', W1, W2, hi, hm, hW, hsub, rfl⟩ :=
      chain_subst_typed t (a + 1) tb (EVar e C) B' V1 V2 s1
        (by simpa [chainReturnsVar] using hc) hB' hv' hV
    refine ⟨(false, C) :: D, m, s', W1, W2, hi, by simpa [tabsCount] using hm, hW, ?_, rfl⟩
    simp only [subst]
    rw [hs1, Nat.add_comm 1 a, hsub]
    rfl
  | TAbs C t, a, tb, e, B, V1, V2, s, hc, ht, hv, hV => by
    obtain ⟨B', hB', rfl⟩ := getTyp_tabs_inv ht
    obtain ⟨V2', hV2'⟩ := tshift_binderTy b V1 V2
    have hv' : getVar (EBound e C) a = some (binderTy b (tshift 0 V1) V2') := by
      simp [getVar, hv, hV2']
    obtain ⟨D, m, s', W1, W2, hi, hm, hW, hsub, rfl⟩ :=
      chain_subst_typed t a (tb + 1) (EBound e C) B' (tshift 0 V1) V2' s
        (by simpa [chainReturnsVar] using hc) hB' hv' (fvGe_tshift hV)
    refine ⟨(true, C) :: D, m, s', W1, W2, hi, by simp [tabsCount]; omega, hW, ?_, rfl⟩
    simp only [subst]
    rw [hsub]
    rfl
  | App _ _, _, _, _, _, _, _, _, hc, _, _, _ => by simp [chainReturnsVar] at hc
  | TApp _ _, _, _, _, _, _, _, _, hc, _, _, _ => by simp [chainReturnsVar] at hc

theorem capturingRedex_true {t : Term} (h : capturingRedex t = true) :
    ∃ A body arg i, t = App (Abs A body) arg ∧ headTVar A arg = some i ∧
      chainReturnsVar i body 0 0 = true := by
  unfold capturingRedex at h
  split at h
  · rename_i A body arg
    split at h
    · rename_i i hi
      exact ⟨A, body, arg, i, rfl, hi, h⟩
    · simp at h
  · simp at h

theorem headTVar_some {A : Typ} {arg : Term} {i : Nat} (h : headTVar A arg = some i) :
    ∃ b A1 A2 s, A = binderTy b A1 A2 ∧ arg = binderTm b (TVar i) s := by
  unfold headTVar at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact ⟨false, _, _, _, rfl, rfl⟩
  · simp only [Option.some.injEq] at h; subst h; exact ⟨true, _, _, _, rfl, rfl⟩
  · simp at h

theorem fromMaybe_pstep_binderTm (b : Bool) (C : Typ) (s : Term) :
    fromMaybe (binderTm b C s) (pstep (binderTm b C s)) = binderTm b C (fromMaybe s (pstep s)) := by
  cases b <;> cases hs : pstep s <;> simp [binderTm, pstep, hs, fromMaybe]

theorem redex_inv {f : Nat} {t : Term} {e : Env} {ty : Typ} (hc : capturingRedex t = true)
    (ht : getTyp f e t = some ty) : ∃ t', pstep t = some t' ∧ Inv t' ty := by
  obtain ⟨A, body, arg, i, rfl, hh, hcr⟩ := capturingRedex_true hc
  obtain ⟨b, A1, A2, s, rfl, rfl⟩ := headTVar_some hh
  obtain ⟨T1, T11, h1, hp⟩ := getTyp_app_inv ht
  obtain ⟨B, hB, rfl⟩ := getTyp_abs_inv h1
  have hty : ty = B := by
    have := promoteTVar_arr hp
    simp only [Typ.Arr.injEq] at this
    exact this.2
  subst hty
  have hv : getVar (EVar e (binderTy b A1 A2)) 0 = some (binderTy b A1 A2) := rfl
  obtain ⟨D, m, s', W1, W2, hi, hm, hW, hsub, rfl⟩ :=
    chain_subst_typed body 0 0 _ _ A1 A2 (fromMaybe s (pstep s)) hcr hB hv (fvGe_zero 0 A1)
  refine ⟨wrapTm D (binderTm b (TVar i) s'), ?_,
    D, b, i, m, s', W1, W2, hi, by simpa using hm, hW, rfl, rfl⟩
  rw [pstep.eq_2, pstep_chain body 0 0 hcr, fromMaybe_pstep_binderTm, ← hsub]
  rfl

/-! ## The spine above the redex -/

theorem spine_inv {f : Nat} : ∀ (t : Term) (e : Env) (ty : Typ), underBinders t = true →
    getTyp f e t = some ty → ∃ t', pstep t = some t' ∧ Inv t' ty
  | Abs T s, e, ty, hu, ht => by
    obtain ⟨S, hS, rfl⟩ := getTyp_abs_inv ht
    obtain ⟨s', hs', hinv⟩ := spine_inv s (EVar e T) S (by simpa [underBinders] using hu) hS
    exact ⟨Abs T s', by simp [pstep, hs'], Inv_abs T hinv⟩
  | TAbs T s, e, ty, hu, ht => by
    obtain ⟨S, hS, rfl⟩ := getTyp_tabs_inv ht
    obtain ⟨s', hs', hinv⟩ := spine_inv s (EBound e T) S (by simpa [underBinders] using hu) hS
    exact ⟨TAbs T s', by simp [pstep, hs'], Inv_tabs T hinv⟩
  | TApp (TAbs T s) U, e, ty, hu, ht => by
    obtain ⟨T1, T11, T12, h1, hp, rfl⟩ := getTyp_tapp_inv ht
    obtain ⟨S, hS, rfl⟩ := getTyp_tabs_inv h1
    have h12 : T12 = S := by
      have := promoteTVar_all hp
      simp only [Typ.All.injEq] at this
      exact this.2
    subst h12
    obtain ⟨s', hs', hinv⟩ := spine_inv s (EBound e T) T12 (by simpa [underBinders] using hu) hS
    exact ⟨substTyp s' 0 U, by rw [pstep.eq_5, hs']; rfl, Inv_subst 0 U hinv⟩
  | App t1 t2, e, ty, hu, ht => redex_inv (by simpa [underBinders] using hu) ht
  | Var _, _, _, hu, _ => by simp [underBinders, capturingRedex] at hu
  | TApp (Var _) _, _, _, hu, _ => by simp [underBinders, capturingRedex] at hu
  | TApp (Abs _ _) _, _, _, hu, _ => by simp [underBinders, capturingRedex] at hu
  | TApp (App _ _) _, _, _, hu, _ => by simp [underBinders, capturingRedex] at hu
  | TApp (TApp _ _) _, _, _, hu, _ => by simp [underBinders, capturingRedex] at hu

/-! ## Bug soundness -/

/-- **BS**: every valid member of b fails `SinglePreserve` on the buggy code. The reduct's check
fails at every fuel, not only at 1000. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  unfold Valid at hv
  unfold member at hm
  obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hv
  obtain ⟨t', hst, D, b, i, m, s, W1, W2, hi, _, hW, rfl, rfl⟩ := spine_inv x.t .Empty ty hm hty
  unfold P Etna.Holds
  intro hP
  apply hP
  unfold SpecSb_subst_tabs_no_shift.prop_SinglePreserve
  rw [hty]
  dsimp only
  rw [hst]
  simp only [mtypeCheck, typeCheck]
  cases hr : getTyp 1000 .Empty (wrapTm D (binderTm b (TVar i) s)) with
  | none => rfl
  | some ty' =>
    obtain ⟨e', X, hX, rfl⟩ := getTyp_wrapTm D hr
    obtain ⟨Y, rfl⟩ := getTyp_binderTm hX
    dsimp only
    rw [subCheck_wrapTy_false (subCheck_leaf_false hW hi b Y W2) D 1000 .Empty]

end SystemF.Claims.subst_tabs_no_shift.BS
