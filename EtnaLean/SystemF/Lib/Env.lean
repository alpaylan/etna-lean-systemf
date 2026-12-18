import EtnaLean.SystemF.Lib.Typ
/-!
# System F: environments (`getBound`, `getVar`, `wfTyp`, `wfEnv`)

`nb e` counts the type bindings of `e`. A type is well formed in `e` exactly when it is closed
under `nb e` type variables (`wfTyp_eq`), and the bounds and variable types an environment
returns are well formed in it when the environment is.
-/

namespace SystemF.Lib
open SystemF Typ Env SystemF.Impl

/-- The number of type bindings (`EBound`). -/
def nb : Env → Nat
  | .Empty => 0
  | EVar e _ => nb e
  | EBound e _ => nb e + 1

/-! ## Equation lemmas -/

@[simp] theorem getBound_empty (x : Nat) : getBound .Empty x = none := rfl

@[simp] theorem getBound_evar (e : Env) (T : Typ) (x : Nat) :
    getBound (EVar e T) x = getBound e x := rfl

@[simp] theorem getBound_ebound_zero (e : Env) (T : Typ) :
    getBound (EBound e T) 0 = some (tshift 0 T) := rfl

@[simp] theorem getBound_ebound_succ (e : Env) (T : Typ) (x : Nat) :
    getBound (EBound e T) (x + 1) = (getBound e x).map (tshift 0) := by
  simp only [getBound, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
  cases getBound e x <;> rfl

@[simp] theorem getVar_empty (x : Nat) : getVar .Empty x = none := rfl

@[simp] theorem getVar_evar_zero (e : Env) (T : Typ) : getVar (EVar e T) 0 = some T := rfl

@[simp] theorem getVar_evar_succ (e : Env) (T : Typ) (x : Nat) :
    getVar (EVar e T) (x + 1) = getVar e x := rfl

@[simp] theorem getVar_ebound (e : Env) (T : Typ) (x : Nat) :
    getVar (EBound e T) x = (getVar e x).map (tshift 0) := by
  simp only [getVar]
  cases getVar e x <;> rfl

@[simp] theorem wfEnv_empty : wfEnv .Empty = true := rfl

@[simp] theorem wfEnv_evar (e : Env) (T : Typ) : wfEnv (EVar e T) = (wfTyp e T && wfEnv e) := rfl

@[simp] theorem wfEnv_ebound (e : Env) (T : Typ) :
    wfEnv (EBound e T) = (wfTyp e T && wfEnv e) := rfl

/-! ## Well-formedness is closedness -/

theorem getBound_isSome (e : Env) (x : Nat) : (getBound e x).isSome = decide (x < nb e) := by
  induction e generalizing x with
  | Empty => simp [nb]
  | EVar e T ih => exact ih x
  | EBound e T ih =>
    cases x with
    | zero => simp [nb]
    | succ x => simp only [getBound_ebound_succ, Option.isSome_map, ih, nb]; simp

theorem wfTyp_eq (e : Env) (T : Typ) : wfTyp e T = tcl (nb e) T := by
  induction T generalizing e with
  | Top => rfl
  | TVar x =>
    have h := getBound_isSome e x
    simp only [wfTyp, tcl]
    cases hb : getBound e x <;> simp_all
  | Arr a b iha ihb => simp only [wfTyp, tcl, iha, ihb]
  | All a b iha ihb => simp only [wfTyp, tcl, iha, ihb, nb]

theorem wfTyp_tvar (e : Env) (x : Nat) : wfTyp e (TVar x) = decide (x < nb e) := by
  rw [wfTyp_eq]; rfl

theorem getBound_wf {e : Env} {x : Nat} {U : Typ} (he : wfEnv e = true)
    (h : getBound e x = some U) : wfTyp e U = true := by
  induction e generalizing x U with
  | Empty => simp at h
  | EVar e T ih =>
    simp only [wfEnv_evar, Bool.and_eq_true] at he
    simp only [getBound_evar] at h
    have := ih he.2 h
    rw [wfTyp_eq] at this ⊢
    exact this
  | EBound e T ih =>
    simp only [wfEnv_ebound, Bool.and_eq_true] at he
    rw [wfTyp_eq]
    cases x with
    | zero =>
      simp only [getBound_ebound_zero, Option.some.injEq] at h
      subst h
      rw [wfTyp_eq] at he
      exact tcl_tshift he.1 (Nat.zero_le _)
    | succ x =>
      simp only [getBound_ebound_succ, Option.map_eq_some_iff] at h
      obtain ⟨U', hU', rfl⟩ := h
      have := ih he.2 hU'
      rw [wfTyp_eq] at this
      exact tcl_tshift this (Nat.zero_le _)

theorem getVar_wf {e : Env} {x : Nat} {U : Typ} (he : wfEnv e = true)
    (h : getVar e x = some U) : wfTyp e U = true := by
  induction e generalizing x U with
  | Empty => simp at h
  | EVar e T ih =>
    simp only [wfEnv_evar, Bool.and_eq_true] at he
    rw [wfTyp_eq]
    simp only [nb]
    cases x with
    | zero =>
      simp only [getVar_evar_zero, Option.some.injEq] at h
      subst h
      rw [← wfTyp_eq]; exact he.1
    | succ x =>
      simp only [getVar_evar_succ] at h
      rw [← wfTyp_eq]; exact ih he.2 h
  | EBound e T ih =>
    simp only [wfEnv_ebound, Bool.and_eq_true] at he
    simp only [getVar_ebound, Option.map_eq_some_iff] at h
    obtain ⟨U', hU', rfl⟩ := h
    have := ih he.2 hU'
    rw [wfTyp_eq] at this ⊢
    exact tcl_tshift this (Nat.zero_le _)

/-- `wfTyp` depends only on the number of type bindings. -/
theorem wfTyp_ebound_iff (e : Env) (A B T : Typ) : wfTyp (EBound e A) T = wfTyp (EBound e B) T := by
  simp only [wfTyp_eq, nb]

@[simp] theorem wfTyp_evar (e : Env) (A T : Typ) : wfTyp (EVar e A) T = wfTyp e T := by
  simp only [wfTyp_eq, nb]

end SystemF.Lib
