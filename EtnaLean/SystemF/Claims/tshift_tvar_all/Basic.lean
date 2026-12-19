import EtnaLean.SystemF.Claims.tshift_tvar_all.Pred
/-!
# SystemF/tshift_tvar_all: basic facts about the buggy code

The mutant's `tshift c (TVar y)` is `TVar (1 + y)` for every `y`: it ignores the cutoff, so it
adds one to *every* type variable, bound or free. `tshift_eq_bump` states this as
`Sb.tshift c T = bump 1 T`. Everything the checker reads from the environment is then a `bump` of
an annotation (`getVar_*`, `getBound_eq`), and `bump` keeps the head constructor (`typHead_bump`).

Also here: the equation lemmas of the buggy `pstep` (as `red t`, "the parallel reduct of `t`, or
`t`"), and `subCheck_false_of_headNotSub`: b's head test `headNotSub` really refutes `subCheck`.
-/

namespace SystemF.Claims.tshift_tvar_all
open SystemF Typ Term Env

namespace Sb
export SystemF.Sb_tshift_tvar_all (tshift shift shiftTyp tsubst subst substTyp fromMaybe pstep
  getVar getBound wfTyp wfEnv promoteTVar subCheck getTyp typeCheck)
end Sb

/-! ## `bump`: what the buggy `tshift` computes -/

/-- Add `d` to every type variable, bound or free. -/
def bump (d : Nat) : Typ → Typ
  | Top => Top
  | TVar y => TVar (y + d)
  | Arr a b => Arr (bump d a) (bump d b)
  | All a b => All (bump d a) (bump d b)

theorem tshift_eq_bump (x : Nat) (T : Typ) : Sb.tshift x T = bump 1 T := by
  induction T generalizing x <;> simp [Sb_tshift_tvar_all.tshift, bump, Nat.add_comm, *]

theorem bump_bump (a b : Nat) (T : Typ) : bump a (bump b T) = bump (b + a) T := by
  induction T <;> simp [bump, Nat.add_assoc, *]

@[simp] theorem bump_zero (T : Typ) : bump 0 T = T := by
  induction T <;> simp [bump, *]

@[simp] theorem typHead_bump (d : Nat) (T : Typ) : typHead (bump d T) = typHead T := by
  cases T <;> rfl

theorem bump_ne_top {d : Nat} {S : Typ} (h : S ≠ Top) : bump d S ≠ Top := by
  cases S <;> simp_all [bump]

/-- A bumped type is a type variable only at index `≥ d`. -/
theorem bump_eq_tvar {d j : Nat} {S : Typ} (h : bump d S = TVar j) : d ≤ j := by
  cases S <;> simp_all [bump]; omega

theorem typHead_tsubst {T : Typ} (x : Nat) (S : Typ) (h : typHead T ≠ 1) :
    typHead (Sb.tsubst T x S) = typHead T := by
  cases T <;> simp_all [typHead, Sb_tshift_tvar_all.tsubst]

/-- `headNotSub o s` refutes `subCheck X Y` whenever `X` has `o`'s head and `Y` has `s`'s. -/
theorem subCheck_false_of_headNotSub {o s X Y : Typ} (h : headNotSub o s = true)
    (hX : typHead X = typHead o) (hY : typHead Y = typHead s) {n : Nat} {E : Env} :
    Sb.subCheck n E X Y = false := by
  cases n with
  | zero => simp [Sb_tshift_tvar_all.subCheck]
  | succ n =>
    cases X <;> cases Y <;> cases o <;> cases s <;>
      simp_all [headNotSub, typHead, Sb_tshift_tvar_all.subCheck]

theorem headNotSub_ne_top {o s : Typ} (h : headNotSub o s = true) : s ≠ Top := by
  rintro rfl; cases o <;> simp [headNotSub, typHead] at h

theorem headNotSub_head {o s : Typ} (h : headNotSub o s = true) : typHead o ≠ 1 := by
  cases o <;> cases s <;> simp_all [headNotSub, typHead]

/-! ## Environments -/

/-- The bounds of an environment's type variables, innermost first. -/
def bounds : Env → List Typ
  | .Empty => []
  | EVar e _ => bounds e
  | EBound e ty => ty :: bounds e

theorem getBound_eq (e : Env) (i : Nat) :
    Sb.getBound e i = (nthTyp (bounds e) i).map (bump (i + 1)) := by
  induction e generalizing i with
  | Empty => simp [Sb_tshift_tvar_all.getBound, bounds, nthTyp]
  | EVar e _ ih => simp [Sb_tshift_tvar_all.getBound, bounds, ih]
  | EBound e ty ih =>
    cases i with
    | zero => simp [Sb_tshift_tvar_all.getBound, bounds, nthTyp, tshift_eq_bump]
    | succ i =>
      simp only [Sb_tshift_tvar_all.getBound, bounds, nthTyp, ih]
      cases h : nthTyp (bounds e) i <;> simp [h, tshift_eq_bump, bump_bump]

@[simp] theorem getVar_evar_zero (e : Env) (ty : Typ) : Sb.getVar (EVar e ty) 0 = some ty := by
  simp [Sb_tshift_tvar_all.getVar]

@[simp] theorem getVar_evar_succ (e : Env) (ty : Typ) (n : Nat) :
    Sb.getVar (EVar e ty) (n + 1) = Sb.getVar e n := by
  simp [Sb_tshift_tvar_all.getVar]

@[simp] theorem getVar_ebound (e : Env) (ty : Typ) (n : Nat) :
    Sb.getVar (EBound e ty) n = (Sb.getVar e n).map (bump 1) := by
  simp only [Sb_tshift_tvar_all.getVar]
  cases Sb.getVar e n <;> simp [tshift_eq_bump]

theorem nthTyp_append (P L : List Typ) (i : Nat) : nthTyp (P ++ L) (P.length + i) = nthTyp L i := by
  induction P with
  | nil => simp
  | cons b P ih => simp [nthTyp, Nat.add_right_comm, ih]

theorem nthTyp_append_lt (P L : List Typ) (i : Nat) (h : i < P.length) :
    nthTyp (P ++ L) i = nthTyp P i := by
  induction P generalizing i with
  | nil => simp at h
  | cons b P ih => cases i <;> simp_all [nthTyp]

/-! ## The checker on non-variables -/

/-- `promoteTVar` returns a type that is not a variable as it is (or fails). -/
theorem promoteTVar_of_head {n : Nat} {e : Env} {T R : Typ} (hT : typHead T ≠ 1)
    (h : Sb.promoteTVar n e T = some R) : R = T := by
  cases n with
  | zero => simp [Sb_tshift_tvar_all.promoteTVar] at h
  | succ n =>
    cases T <;> simp_all [typHead, Sb_tshift_tvar_all.promoteTVar]
    all_goals (split at h <;> simp_all)

/-- `subCheck (m+1) E (TVar i) Y`, for `Y` neither `Top` nor `TVar i`, goes to `i`'s bound. -/
theorem subCheck_tvar_false {E : Env} {i : Nat} {Y : Typ} (hTop : Y ≠ Top) (hVar : Y ≠ TVar i)
    (hB : ∀ B, Sb.getBound E i = some B → ∀ m, Sb.subCheck m E B Y = false) (m : Nat) :
    Sb.subCheck m E (TVar i) Y = false := by
  cases m with
  | zero => simp [Sb_tshift_tvar_all.subCheck]
  | succ m =>
    cases Y with
    | Top => exact absurd rfl hTop
    | TVar j =>
      have hij : i ≠ j := fun h => hVar (by rw [h])
      simp only [Sb_tshift_tvar_all.subCheck, TVar.injEq, hij, ite_false]
      cases hb : Sb.getBound E i with
      | none => rfl
      | some B => exact hB B hb m
    | Arr a b =>
      simp only [Sb_tshift_tvar_all.subCheck, reduceCtorEq, ite_false]
      cases hb : Sb.getBound E i with
      | none => rfl
      | some B => exact hB B hb m
    | All a b =>
      simp only [Sb_tshift_tvar_all.subCheck, reduceCtorEq, ite_false]
      cases hb : Sb.getBound E i with
      | none => rfl
      | some B => exact hB B hb m

/-- Arrows: a refuted codomain refutes the arrow. -/
theorem subCheck_arr_false {E : Env} {A A' X Y : Typ} (h : ∀ m, Sb.subCheck m E X Y = false)
    (m : Nat) : Sb.subCheck m E (Arr A X) (Arr A' Y) = false := by
  cases m <;> simp [Sb_tshift_tvar_all.subCheck, h]

/-- Quantifiers: a refuted body (under the right-hand bound) refutes the quantifier. -/
theorem subCheck_all_false {E : Env} {A A' X Y : Typ}
    (h : ∀ m, Sb.subCheck m (EBound E A') X Y = false) (m : Nat) :
    Sb.subCheck m E (All A X) (All A' Y) = false := by
  cases m <;> simp [Sb_tshift_tvar_all.subCheck, h]

/-! ## Inverting `getTyp` -/

theorem getTyp_var_inv {f : Nat} {e : Env} {j : Nat} {T : Typ}
    (h : Sb.getTyp f e (Var j) = some T) : Sb.getVar e j = some T := by
  simp only [Sb_tshift_tvar_all.getTyp] at h
  split at h <;> simp_all

theorem getTyp_abs_inv {f : Nat} {e : Env} {A : Typ} {t : Term} {T : Typ}
    (h : Sb.getTyp f e (Abs A t) = some T) :
    ∃ T2, Sb.getTyp f (EVar e A) t = some T2 ∧ T = Arr A T2 := by
  simp only [Sb_tshift_tvar_all.getTyp] at h
  split at h <;> simp_all

theorem getTyp_tabs_inv {f : Nat} {e : Env} {A : Typ} {t : Term} {T : Typ}
    (h : Sb.getTyp f e (TAbs A t) = some T) :
    ∃ T2, Sb.getTyp f (EBound e A) t = some T2 ∧ T = All A T2 := by
  simp only [Sb_tshift_tvar_all.getTyp] at h
  split at h <;> simp_all

theorem getTyp_tapp_inv {f : Nat} {e : Env} {t : Term} {S T : Typ}
    (h : Sb.getTyp f e (TApp t S) = some T) :
    ∃ T1 A B, Sb.getTyp f e t = some T1 ∧ Sb.promoteTVar f e T1 = some (All A B) ∧
      T = Sb.tsubst B 0 S := by
  simp only [Sb_tshift_tvar_all.getTyp] at h
  split at h
  · rename_i T1 hT1
    split at h
    · rename_i A B hp
      split at h
      · simp at h; exact ⟨T1, A, B, hT1, hp, h.symm⟩
      · simp at h
    · simp at h
  · simp at h

/-! ## The buggy `pstep` -/

/-- The parallel reduct of `t`, or `t` itself when nothing reduces. -/
def red (t : Term) : Term := Sb.fromMaybe t (Sb.pstep t)

@[simp] theorem fromMaybe_none (t : Term) : Sb.fromMaybe t none = t := rfl
@[simp] theorem fromMaybe_some (t t' : Term) : Sb.fromMaybe t (some t') = t' := rfl

theorem pstep_var (j : Nat) : Sb.pstep (Var j) = none := by
  simp [Sb_tshift_tvar_all.pstep]

theorem pstep_abs (ty : Typ) (t : Term) : Sb.pstep (Abs ty t) = (Sb.pstep t).map (Abs ty) := by
  rw [Sb_tshift_tvar_all.pstep.eq_1]; cases Sb.pstep t <;> rfl

theorem pstep_tabs (ty : Typ) (t : Term) : Sb.pstep (TAbs ty t) = (Sb.pstep t).map (TAbs ty) := by
  rw [Sb_tshift_tvar_all.pstep.eq_4]; cases Sb.pstep t <;> rfl

theorem pstep_beta (ty : Typ) (f a : Term) :
    Sb.pstep (App (Abs ty f) a) = some (Sb.subst (red f) 0 (red a)) := by
  rw [Sb_tshift_tvar_all.pstep.eq_2]; rfl

theorem pstep_tbeta (B : Typ) (t : Term) (S : Typ) :
    Sb.pstep (TApp (TAbs B t) S) = some (Sb.substTyp (red t) 0 S) := by
  rw [Sb_tshift_tvar_all.pstep.eq_5]; rfl

theorem pstep_tapp {t : Term} (S : Typ) (h : ∀ a b, t ≠ TAbs a b) :
    Sb.pstep (TApp t S) = (Sb.pstep t).map (TApp · S) := by
  rw [Sb_tshift_tvar_all.pstep.eq_6 _ _ (fun a b hab => h a b hab)]; cases Sb.pstep t <;> rfl

theorem pstep_app_left {t1 t1' : Term} (t2 : Term) (h : ∀ a b, t1 ≠ Abs a b)
    (h1 : Sb.pstep t1 = some t1') : Sb.pstep (App t1 t2) = some (App t1' (red t2)) := by
  rw [Sb_tshift_tvar_all.pstep.eq_3 _ _ (fun a b hab => h a b hab), h1]; rfl

theorem pstep_app_right {t2 t2' : Term} (t1 : Term) (h : ∀ a b, t1 ≠ Abs a b)
    (h2 : Sb.pstep t2 = some t2') : Sb.pstep (App t1 t2) = some (App (red t1) t2') := by
  rw [Sb_tshift_tvar_all.pstep.eq_3 _ _ (fun a b hab => h a b hab), h2]
  cases h1 : Sb.pstep t1 <;> simp [red, h1]

@[simp] theorem red_var (j : Nat) : red (Var j) = Var j := by simp [red, pstep_var]

@[simp] theorem red_abs (ty : Typ) (t : Term) : red (Abs ty t) = Abs ty (red t) := by
  simp only [red, pstep_abs]; cases Sb.pstep t <;> rfl

@[simp] theorem red_tabs (ty : Typ) (t : Term) : red (TAbs ty t) = TAbs ty (red t) := by
  simp only [red, pstep_tabs]; cases Sb.pstep t <;> rfl

theorem red_app {t1 : Term} (t2 : Term) (h : ∀ a b, t1 ≠ Abs a b) :
    red (App t1 t2) = App (red t1) (red t2) := by
  simp only [red]
  rw [Sb_tshift_tvar_all.pstep.eq_3 _ _ (fun a b hab => h a b hab)]
  cases Sb.pstep t1 <;> cases Sb.pstep t2 <;> rfl

theorem red_tapp {t : Term} (S : Typ) (h : ∀ a b, t ≠ TAbs a b) :
    red (TApp t S) = TApp (red t) S := by
  simp only [red, pstep_tapp S h]; cases Sb.pstep t <;> rfl

theorem red_of_none {t : Term} (h : Sb.pstep t = none) : red t = t := by simp [red, h]

end SystemF.Claims.tshift_tvar_all
