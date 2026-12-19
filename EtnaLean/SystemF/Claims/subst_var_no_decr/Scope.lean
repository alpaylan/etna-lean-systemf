import EtnaLean.SystemF.Claims.subst_var_no_decr.Pred
/-!
# SystemF/subst_var_no_decr: scope lemmas for bug soundness (buggy code only)

`hasFree k t` says that `t` has a term-variable occurrence pointing past the `k` term binders just
outside `t`. The chain behind BS (`escapesScope_sbRed`): if the blind predicate's `escapesScope k t`
holds, then the buggy reduct `sbRed t = fromMaybe t (pstep t)` has `hasFree k`. The buggy `subst`
leaves every `Var y` with `y` past the substituted index unchanged (`hasFree_subst_above`), and
copies the argument, shifted, into every use of the bound variable (`hasFree_subst_uses`).
A typed term has no such occurrence (`getTyp_closed`).

Everything here is about `SystemF.Sb_subst_var_no_decr` and uses only its definitions.
-/

namespace SystemF.Claims.subst_var_no_decr
open SystemF Typ Term Env SystemF.Sb_subst_var_no_decr

/-! ## Free occurrences -/

/-- `hasFree k t`: `t` has an occurrence `Var y` with `y ≥ k + d`, where `d` is the number of `Abs`
above it inside `t`, i.e. `y` points past the `k` term binders just outside `t`. -/
def hasFree : Nat → Term → Bool
  | k, Var y => k ≤ y
  | k, Abs _ b => hasFree (k + 1) b
  | k, App a c => hasFree k a || hasFree k c
  | k, TAbs _ b => hasFree k b
  | k, TApp a _ => hasFree k a

/-- `usesVar x t`: `t` has an occurrence of the variable bound `x` term binders outside it, on any
path (the weak form of the blind predicate's `usesBoundVar`). -/
def usesVar : Nat → Term → Bool
  | x, Var y => y == x
  | x, Abs _ b => usesVar (x + 1) b
  | x, App a c => usesVar x a || usesVar x c
  | x, TAbs _ b => usesVar x b
  | x, TApp a _ => usesVar x a

theorem hasFree_mono {j k : Nat} (hjk : j ≤ k) {t : Term} (h : hasFree k t = true) :
    hasFree j t = true := by
  induction t generalizing j k with
  | Var y => simp only [hasFree, decide_eq_true_eq] at *; omega
  | Abs T b ih => exact ih (by omega : j + 1 ≤ k + 1) h
  | App a c iha ihc =>
    simp only [hasFree, Bool.or_eq_true] at *
    exact h.imp (iha hjk) (ihc hjk)
  | TAbs T b ih => exact ih hjk h
  | TApp a T ih => exact ih hjk h

/-- `shift c` with `c ≤ j` moves every occurrence pointing past `j` binders past `j + 1`. -/
theorem hasFree_shift (s : Term) (c j : Nat) (hcj : c ≤ j) :
    hasFree (j + 1) (shift (c : Int) s) = hasFree j s := by
  induction s generalizing c j with
  | Var y =>
    simp only [shift, Int.toNat_natCast]
    split <;> simp only [hasFree, decide_eq_decide] <;> omega
  | Abs T b ih =>
    simp only [shift, Int.toNat_natCast, hasFree]
    exact ih (1 + c) (j + 1) (by omega)
  | App a c' iha ihc => simp only [shift, hasFree, iha c j hcj, ihc c j hcj]
  | TAbs T b ih => simp only [shift, hasFree, ih c j hcj]
  | TApp a T ih => simp only [shift, hasFree, ih c j hcj]

theorem hasFree_shift_zero (s : Term) (j : Nat) : hasFree (j + 1) (shift 0 s) = hasFree j s := by
  simpa using hasFree_shift s 0 j (Nat.zero_le j)

theorem hasFree_shiftTyp (s : Term) (n j : Nat) : hasFree j (shiftTyp n s) = hasFree j s := by
  induction s generalizing n j <;> simp only [shiftTyp, hasFree, *]

theorem hasFree_substTyp (s : Term) (n j : Nat) (P : Typ) :
    hasFree j (substTyp s n P) = hasFree j s := by
  induction s generalizing n j P <;> simp only [substTyp, hasFree, *]

theorem usesVar_substTyp (s : Term) (n x : Nat) (P : Typ) :
    usesVar x (substTyp s n P) = usesVar x s := by
  induction s generalizing n x P <;> simp only [substTyp, usesVar, *]

/-! ## The buggy `subst` -/

/-- The mutation: an occurrence past the substituted index `x` is kept as is (not decremented). -/
theorem hasFree_subst_above (u s : Term) (x j : Nat) (hxj : x < j) (h : hasFree j u = true) :
    hasFree j (subst u x s) = true := by
  induction u generalizing x j s with
  | Var y =>
    simp only [hasFree, decide_eq_true_eq] at h
    simp only [subst, show ¬ y < x by omega, show ¬ y = x by omega, ↓reduceIte, hasFree,
      decide_eq_true_eq]
    exact h
  | Abs T b ih => exact ih (shift 0 s) (1 + x) (j + 1) (by omega) h
  | App a c iha ihc =>
    simp only [hasFree, subst, Bool.or_eq_true] at *
    exact h.imp (iha s x j hxj) (ihc s x j hxj)
  | TAbs T b ih => exact ih (shiftTyp 0 s) x j hxj h
  | TApp a T ih => exact ih s x j hxj h

/-- Substituting into a use of the bound variable copies the (shifted) argument there. -/
theorem hasFree_subst_uses (u s : Term) (x j : Nat) (hu : usesVar x u = true)
    (hs : hasFree j s = true) : hasFree j (subst u x s) = true := by
  induction u generalizing x j s with
  | Var y =>
    simp only [usesVar, beq_iff_eq] at hu
    simp only [subst, hu, Nat.lt_irrefl, ↓reduceIte]
    exact hs
  | Abs T b ih =>
    simp only [usesVar] at hu
    simp only [subst, hasFree]
    exact ih (shift 0 s) (1 + x) (j + 1) (by rw [Nat.add_comm]; exact hu)
      (by rw [hasFree_shift_zero]; exact hs)
  | App a c iha ihc =>
    simp only [usesVar, Bool.or_eq_true] at hu
    simp only [subst, hasFree, Bool.or_eq_true]
    exact hu.imp (fun h => iha s x j h hs) (fun h => ihc s x j h hs)
  | TAbs T b ih => exact ih (shiftTyp 0 s) x j hu (by rw [hasFree_shiftTyp]; exact hs)
  | TApp a T ih => exact ih s x j hu hs

/-! ## The buggy reduct -/

/-- The buggy reduct, `t` itself when `pstep` finds nothing to reduce. -/
def sbRed (t : Term) : Term := fromMaybe t (pstep t)

theorem sbRed_var (y : Nat) : sbRed (Var y) = Var y := rfl

theorem sbRed_abs (T : Typ) (b : Term) : sbRed (Abs T b) = Abs T (sbRed b) := by
  unfold sbRed; rw [pstep.eq_1]; cases pstep b <;> rfl

theorem sbRed_app_abs (T : Typ) (b a : Term) :
    sbRed (App (Abs T b) a) = subst (sbRed b) 0 (sbRed a) := by
  unfold sbRed; rw [pstep.eq_2]; rfl

theorem sbRed_app {a : Term} (c : Term) (h : ∀ T b, a = Abs T b → False) :
    sbRed (App a c) = App (sbRed a) (sbRed c) := by
  unfold sbRed; rw [pstep.eq_3 _ _ h]; cases pstep a <;> cases pstep c <;> rfl

theorem sbRed_tabs (T : Typ) (b : Term) : sbRed (TAbs T b) = TAbs T (sbRed b) := by
  unfold sbRed; rw [pstep.eq_4]; cases pstep b <;> rfl

theorem sbRed_tapp_tabs (T : Typ) (u : Term) (P : Typ) :
    sbRed (TApp (TAbs T u) P) = substTyp (sbRed u) 0 P := by
  unfold sbRed; rw [pstep.eq_5]; rfl

theorem sbRed_tapp {t : Term} (P : Typ) (h : ∀ T u, t = TAbs T u → False) :
    sbRed (TApp t P) = TApp (sbRed t) P := by
  unfold sbRed; rw [pstep.eq_6 _ _ h]; cases pstep t <;> rfl

/-- `usesBoundVar` (redex-free path) survives `pstep` as `usesVar` (any path: type betas move
occurrences under `substTyp`). -/
theorem usesBoundVar_sbRed (x : Nat) (b : Term) (h : usesBoundVar x b = true) :
    usesVar x (sbRed b) = true := by
  induction x, b using usesBoundVar.induct with
  | case1 x y => simpa only [usesBoundVar, sbRed_var, usesVar] using h
  | case2 x T b a => simp only [usesBoundVar] at h; cases h
  | case3 x T b ih => simp only [usesBoundVar] at h; simp only [sbRed_abs, usesVar]; exact ih h
  | case4 x a c hne iha ihc =>
    rw [usesBoundVar.eq_4 _ _ _ hne, Bool.or_eq_true] at h
    simp only [sbRed_app c hne, usesVar, Bool.or_eq_true]
    exact h.imp iha ihc
  | case5 x T b ih => simp only [usesBoundVar] at h; simp only [sbRed_tabs, usesVar]; exact ih h
  | case6 x t P ih =>
    simp only [usesBoundVar] at h
    by_cases ht : ∃ T u, t = TAbs T u
    · obtain ⟨T, u, rfl⟩ := ht
      have := ih h
      simp only [sbRed_tabs, usesVar] at this
      rw [sbRed_tapp_tabs, usesVar_substTyp]; exact this
    · rw [sbRed_tapp P (fun T u hu => ht ⟨T, u, hu⟩)]; exact ih h

/-- The core of BS: an occurrence that `escapesScope k` finds dangles in the buggy reduct. -/
theorem escapesScope_sbRed (k : Nat) (t : Term) (h : escapesScope k t = true) :
    hasFree k (sbRed t) = true := by
  induction k, t using escapesScope.induct with
  | case1 k y => simpa only [escapesScope, sbRed_var, hasFree] using h
  | case2 k T b a ihb iha =>
    simp only [escapesScope, Bool.or_eq_true, Bool.and_eq_true] at h
    rw [sbRed_app_abs]
    rcases h with h | ⟨hu, ha⟩
    · exact hasFree_mono (Nat.le_max_left k 1)
        (hasFree_subst_above _ _ 0 _ (by omega) (ihb h))
    · exact hasFree_subst_uses _ _ 0 k (usesBoundVar_sbRed 0 b hu) (iha ha)
  | case3 k T b ih => simp only [escapesScope] at h; simp only [sbRed_abs, hasFree]; exact ih h
  | case4 k a c hne iha ihc =>
    rw [escapesScope.eq_4 _ _ _ hne, Bool.or_eq_true] at h
    simp only [sbRed_app c hne, hasFree, Bool.or_eq_true]
    exact h.imp iha ihc
  | case5 k T b ih => simp only [escapesScope] at h; simp only [sbRed_tabs, hasFree]; exact ih h
  | case6 k t P ih =>
    simp only [escapesScope] at h
    by_cases ht : ∃ T u, t = TAbs T u
    · obtain ⟨T, u, rfl⟩ := ht
      have := ih h
      simp only [sbRed_tabs, hasFree] at this
      rw [sbRed_tapp_tabs, hasFree_substTyp]; exact this
    · rw [sbRed_tapp P (fun T u hu => ht ⟨T, u, hu⟩)]; exact ih h

/-! ## Typed terms are closed -/

/-- The number of term variables (`EVar`) in an environment. -/
def nvars : Env → Nat
  | .Empty => 0
  | EVar e _ => nvars e + 1
  | EBound e _ => nvars e

theorem getVar_lt (e : Env) (x : Nat) (T : Typ) (h : getVar e x = some T) : x < nvars e := by
  induction e generalizing x T with
  | Empty => simp [getVar] at h
  | EVar e U ih =>
    cases x with
    | zero => simp only [nvars]; omega
    | succ n => simp only [getVar, Nat.add_sub_cancel] at h; simp only [nvars]; have := ih n T h; omega
  | EBound e U ih =>
    simp only [getVar] at h
    split at h
    · next T' hT' => exact ih x T' hT'
    · cases h

/-- A term typed by the buggy checker (any fuel) has no occurrence past its environment's term
variables. -/
theorem getTyp_closed (n : Nat) (e : Env) (t : Term) (T : Typ) (h : getTyp n e t = some T) :
    hasFree (nvars e) t = false := by
  induction t generalizing e T with
  | Var x =>
    simp only [getTyp] at h
    split at h
    · simp only [hasFree, decide_eq_false_iff_not, Nat.not_le]; exact getVar_lt e x T h
    · cases h
  | Abs U b ih =>
    simp only [getTyp] at h
    split at h
    · next B hB => exact ih (EVar e U) B hB
    · cases h
  | App a c iha ihc =>
    simp only [getTyp] at h
    split at h
    · cases h
    · next A hA =>
      split at h
      · split at h
        · next C hC => simp only [hasFree, iha e A hA, ihc e C hC, Bool.or_self]
        · cases h
      · cases h
  | TAbs U b ih =>
    simp only [getTyp] at h
    split at h
    · next B hB => exact ih (EBound e U) B hB
    · cases h
  | TApp a P ih =>
    simp only [getTyp] at h
    split at h
    · next A hA => exact ih e A hA
    · cases h

end SystemF.Claims.subst_var_no_decr
