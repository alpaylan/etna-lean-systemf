import EtnaLean.SystemF.Lib.Rel
/-!
# System F: weakening (inserting a binding)

`InsB k e e'`: `e'` is `e` with a type binding inserted below its `k` innermost type bindings (the
types above it shifted by `tshift`). `InsV k e e'`: `e'` is `e` with a term binding inserted below
its `k` innermost term bindings (types do not mention term variables, so nothing is shifted).
`Sub`, `Promote` and `Typed` are preserved: a type binding shifts types with `tshift k` and terms
with `shiftTyp k`, a term binding shifts terms with `shift k`. Removing an unused term binding
preserves `Sub` and `Promote` too (`Sub.strengthen`, `Promote.strengthen`).
-/

namespace SystemF.Lib
open SystemF Typ Term Env SystemF.Impl

/-! ## Equation lemmas for `shiftTyp` and `shift` -/

@[simp] theorem shiftTyp_var (k x : Nat) : shiftTyp k (Var x) = Var x := rfl

@[simp] theorem shiftTyp_abs (k : Nat) (T : Typ) (t : Term) :
    shiftTyp k (Abs T t) = Abs (tshift k T) (shiftTyp k t) := rfl

@[simp] theorem shiftTyp_app (k : Nat) (t1 t2 : Term) :
    shiftTyp k (App t1 t2) = App (shiftTyp k t1) (shiftTyp k t2) := rfl

@[simp] theorem shiftTyp_tabs (k : Nat) (T : Typ) (t : Term) :
    shiftTyp k (TAbs T t) = TAbs (tshift k T) (shiftTyp (k + 1) t) := by
  simp only [shiftTyp, Nat.add_comm]

@[simp] theorem shiftTyp_tapp (k : Nat) (t : Term) (T : Typ) :
    shiftTyp k (TApp t T) = TApp (shiftTyp k t) (tshift k T) := rfl

theorem shift_var (k x : Nat) :
    shift (k : Int) (Var x) = if k ≤ x then Var (x + 1) else Var x := by
  simp only [shift, Int.toNat_natCast, Nat.add_comm]

@[simp] theorem shift_abs (k : Nat) (T : Typ) (t : Term) :
    shift (k : Int) (Abs T t) = Abs T (shift ((k + 1 : Nat) : Int) t) := by
  simp only [shift, Int.toNat_natCast, Nat.add_comm]

@[simp] theorem shift_app (k : Nat) (t1 t2 : Term) :
    shift (k : Int) (App t1 t2) = App (shift k t1) (shift k t2) := rfl

@[simp] theorem shift_tabs (k : Nat) (T : Typ) (t : Term) :
    shift (k : Int) (TAbs T t) = TAbs T (shift k t) := rfl

@[simp] theorem shift_tapp (k : Nat) (t : Term) (T : Typ) :
    shift (k : Int) (TApp t T) = TApp (shift k t) T := rfl

/-! ## Inserting a type binding -/

/-- `e'` is `e` with a well-formed type binding inserted below its `k` innermost type bindings. -/
inductive InsB : Nat → Env → Env → Prop where
  | here {e : Env} {B : Typ} : wfTyp e B = true → InsB 0 e (EBound e B)
  | var {k : Nat} {e e' : Env} (T : Typ) : InsB k e e' → InsB k (EVar e T) (EVar e' (tshift k T))
  | bound {k : Nat} {e e' : Env} (T : Typ) :
      InsB k e e' → InsB (k + 1) (EBound e T) (EBound e' (tshift k T))

theorem InsB.nb_eq {k : Nat} {e e' : Env} (h : InsB k e e') : nb e' = nb e + 1 ∧ k ≤ nb e := by
  induction h with
  | here => exact ⟨rfl, Nat.zero_le _⟩
  | var _ _ ih => exact ih
  | bound _ _ ih => simp only [nb]; omega

theorem InsB.wfTyp {k : Nat} {e e' : Env} (h : InsB k e e') {T : Typ} (hT : wfTyp e T = true) :
    wfTyp e' (tshift k T) = true := by
  have := h.nb_eq
  rw [wfTyp_eq] at hT ⊢
  rw [this.1]
  exact tcl_tshift hT this.2

theorem InsB.wfEnv {k : Nat} {e e' : Env} (h : InsB k e e') (he : wfEnv e = true) :
    wfEnv e' = true := by
  induction h with
  | here hB => simp only [wfEnv_ebound, hB, he, Bool.and_self]
  | var T h ih =>
    simp only [wfEnv_evar, Bool.and_eq_true] at he ⊢
    exact ⟨h.wfTyp he.1, ih he.2⟩
  | bound T h ih =>
    simp only [wfEnv_ebound, Bool.and_eq_true] at he ⊢
    exact ⟨h.wfTyp he.1, ih he.2⟩

theorem InsB.getBound_lt {k : Nat} {e e' : Env} (h : InsB k e e') {x : Nat} (hx : x < k) :
    getBound e' x = (getBound e x).map (tshift k) := by
  induction h generalizing x with
  | here => omega
  | var _ _ ih => simp only [getBound_evar]; exact ih hx
  | @bound k e e' T _ ih =>
    cases x with
    | zero => simp only [getBound_ebound_zero, Option.map_some, tshift_tshift T (Nat.zero_le k)]
    | succ x =>
      simp only [getBound_ebound_succ, ih (by omega : x < k), Option.map_map]
      congr 1
      funext U
      simp only [Function.comp, tshift_tshift U (Nat.zero_le k)]

theorem InsB.getBound_ge {k : Nat} {e e' : Env} (h : InsB k e e') {x : Nat} (hx : k ≤ x) :
    getBound e' (x + 1) = (getBound e x).map (tshift k) := by
  induction h generalizing x with
  | here => simp only [getBound_ebound_succ]
  | var _ _ ih => simp only [getBound_evar]; exact ih hx
  | @bound k e e' T _ ih =>
    obtain ⟨x, rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    simp only [getBound_ebound_succ, ih (by omega : k ≤ x), Option.map_map]
    congr 1
    funext U
    simp only [Function.comp, tshift_tshift U (Nat.zero_le k)]

/-- The bound of a shifted variable is the shifted bound. -/
theorem InsB.getBound_tshift {k : Nat} {e e' : Env} (h : InsB k e e') {x : Nat} {U : Typ}
    (hb : getBound e x = some U) : ∃ y, tshift k (TVar x) = TVar y ∧ getBound e' y = some (tshift k U) := by
  rw [tshift_tvar]
  split
  · rename_i hx
    exact ⟨x + 1, rfl, by rw [h.getBound_ge hx, hb]; rfl⟩
  · rename_i hx
    exact ⟨x, rfl, by rw [h.getBound_lt (by omega), hb]; rfl⟩

theorem InsB.getVar {k : Nat} {e e' : Env} (h : InsB k e e') (x : Nat) :
    getVar e' x = (getVar e x).map (tshift k) := by
  induction h generalizing x with
  | here => simp only [getVar_ebound]
  | var T _ ih =>
    cases x with
    | zero => rfl
    | succ x => simp only [getVar_evar_succ]; exact ih x
  | @bound k e e' T _ ih =>
    simp only [getVar_ebound, ih x, Option.map_map]
    congr 1
    funext U
    simp only [Function.comp, tshift_tshift U (Nat.zero_le k)]

theorem Sub.weakenB {e : Env} {S T : Typ} (h : Sub e S T) :
    ∀ {k : Nat} {e' : Env}, InsB k e e' → Sub e' (tshift k S) (tshift k T) := by
  induction h with
  | top he hS => intro k e' hi; exact Sub.top (hi.wfEnv he) (hi.wfTyp hS)
  | refl he hx =>
    intro k e' hi
    have := hi.wfTyp hx
    rw [tshift_tvar] at this ⊢
    split <;> (rename_i hc; simp only [hc, ite_true, ite_false] at this
               exact Sub.refl (hi.wfEnv he) this)
  | tvar hb _ ih =>
    intro k e' hi
    obtain ⟨y, hy, hb'⟩ := hi.getBound_tshift hb
    rw [hy]
    exact Sub.tvar hb' (ih hi)
  | arr _ _ ih1 ih2 => intro k e' hi; exact Sub.arr (ih1 hi) (ih2 hi)
  | all _ _ ih1 ih2 =>
    intro k e' hi
    rw [tshift_all, tshift_all]
    exact Sub.all (ih1 hi) (ih2 (InsB.bound _ hi))

theorem tshift_ne_tvar {S : Typ} (hS : ∀ x, S ≠ TVar x) (k : Nat) : ∀ x, tshift k S ≠ TVar x := by
  cases S with
  | TVar y => exact absurd rfl (hS y)
  | _ => intro x; simp

theorem Promote.weakenB {e : Env} {S T : Typ} (h : Promote e S T) :
    ∀ {k : Nat} {e' : Env}, InsB k e e' → Promote e' (tshift k S) (tshift k T) := by
  induction h with
  | tvar hb _ ih =>
    intro k e' hi
    obtain ⟨y, hy, hb'⟩ := hi.getBound_tshift hb
    rw [hy]
    exact Promote.tvar hb' (ih hi)
  | other hS he hwf =>
    intro k e' hi
    exact Promote.other (tshift_ne_tvar hS k) (hi.wfEnv he) (hi.wfTyp hwf)

theorem Typed.weakenB {e : Env} {t : Term} {T : Typ} (h : Typed e t T) :
    ∀ {k : Nat} {e' : Env}, InsB k e e' → Typed e' (shiftTyp k t) (tshift k T) := by
  induction h with
  | var he hx =>
    intro k e' hi
    exact Typed.var (hi.wfEnv he) (by rw [hi.getVar, hx]; rfl)
  | abs _ ih => intro k e' hi; exact Typed.abs (ih (InsB.var _ hi))
  | app _ hp _ hs ih1 ih2 =>
    intro k e' hi
    exact Typed.app (ih1 hi) (hp.weakenB hi) (ih2 hi) (hs.weakenB hi)
  | tabs _ ih => intro k e' hi; rw [shiftTyp_tabs, tshift_all]; exact Typed.tabs (ih (InsB.bound _ hi))
  | @tapp e t1 T1 T11 T12 T2 _ hp hs ih =>
    intro k e' hi
    rw [tshift_tsubst_ge T12 T2 (Nat.zero_le k)]
    have hp' := hp.weakenB hi
    rw [tshift_all] at hp'
    exact Typed.tapp (ih hi) hp' (hs.weakenB hi)

/-! ## Inserting a term binding -/

/-- `e'` is `e` with a term binding of a well-formed type inserted below its `k` innermost term
bindings. -/
inductive InsV : Nat → Env → Env → Prop where
  | here {e : Env} {U : Typ} : wfTyp e U = true → InsV 0 e (EVar e U)
  | var {k : Nat} {e e' : Env} (T : Typ) : InsV k e e' → InsV (k + 1) (EVar e T) (EVar e' T)
  | bound {k : Nat} {e e' : Env} (T : Typ) : InsV k e e' → InsV k (EBound e T) (EBound e' T)

theorem InsV.getBound {k : Nat} {e e' : Env} (h : InsV k e e') (x : Nat) :
    getBound e' x = getBound e x := by
  induction h generalizing x with
  | here => rfl
  | var _ _ ih => exact ih x
  | bound T _ ih =>
    cases x with
    | zero => rfl
    | succ x => simp only [getBound_ebound_succ, ih x]

theorem InsV.nb_eq {k : Nat} {e e' : Env} (h : InsV k e e') : nb e' = nb e := by
  induction h with
  | here => rfl
  | var _ _ ih => exact ih
  | bound _ _ ih => simp only [nb, ih]

theorem InsV.wfTyp_eq {k : Nat} {e e' : Env} (h : InsV k e e') (T : Typ) :
    wfTyp e' T = wfTyp e T := by
  rw [SystemF.Lib.wfTyp_eq, SystemF.Lib.wfTyp_eq, h.nb_eq]

theorem InsV.wfEnv_iff {k : Nat} {e e' : Env} (h : InsV k e e') :
    wfEnv e' = true ↔ wfEnv e = true := by
  induction h with
  | here hU => simp only [wfEnv_evar, hU, Bool.true_and]
  | var T h ih => simp only [wfEnv_evar, Bool.and_eq_true, h.wfTyp_eq, ih]
  | bound T h ih => simp only [wfEnv_ebound, Bool.and_eq_true, h.wfTyp_eq, ih]

theorem InsV.getVar_lt {k : Nat} {e e' : Env} (h : InsV k e e') {x : Nat} (hx : x < k) :
    getVar e' x = getVar e x := by
  induction h generalizing x with
  | here => omega
  | var T _ ih =>
    cases x with
    | zero => rfl
    | succ x => simp only [getVar_evar_succ]; exact ih (by omega)
  | bound T _ ih => simp only [getVar_ebound, ih hx]

theorem InsV.getVar_ge {k : Nat} {e e' : Env} (h : InsV k e e') {x : Nat} (hx : k ≤ x) :
    getVar e' (x + 1) = getVar e x := by
  induction h generalizing x with
  | here => rfl
  | var T _ ih =>
    obtain ⟨x, rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    simp only [getVar_evar_succ]; exact ih (by omega)
  | bound T _ ih => simp only [getVar_ebound, ih hx]

theorem Sub.weakenV {e : Env} {S T : Typ} (h : Sub e S T) :
    ∀ {k : Nat} {e' : Env}, InsV k e e' → Sub e' S T := by
  induction h with
  | top he hS => intro k e' hi; exact Sub.top (hi.wfEnv_iff.2 he) (by rw [hi.wfTyp_eq]; exact hS)
  | refl he hx => intro k e' hi; exact Sub.refl (hi.wfEnv_iff.2 he) (by rw [hi.wfTyp_eq]; exact hx)
  | tvar hb _ ih => intro k e' hi; exact Sub.tvar (by rw [hi.getBound]; exact hb) (ih hi)
  | arr _ _ ih1 ih2 => intro k e' hi; exact Sub.arr (ih1 hi) (ih2 hi)
  | all _ _ ih1 ih2 => intro k e' hi; exact Sub.all (ih1 hi) (ih2 (InsV.bound _ hi))

theorem Sub.strengthen {e' : Env} {S T : Typ} (h : Sub e' S T) :
    ∀ {k : Nat} {e : Env}, InsV k e e' → Sub e S T := by
  induction h with
  | top he hS => intro k e hi; exact Sub.top (hi.wfEnv_iff.1 he) (by rw [← hi.wfTyp_eq]; exact hS)
  | refl he hx => intro k e hi; exact Sub.refl (hi.wfEnv_iff.1 he) (by rw [← hi.wfTyp_eq]; exact hx)
  | tvar hb _ ih => intro k e hi; exact Sub.tvar (by rw [← hi.getBound]; exact hb) (ih hi)
  | arr _ _ ih1 ih2 => intro k e hi; exact Sub.arr (ih1 hi) (ih2 hi)
  | all _ _ ih1 ih2 => intro k e hi; exact Sub.all (ih1 hi) (ih2 (InsV.bound _ hi))

theorem Promote.weakenV {e : Env} {S T : Typ} (h : Promote e S T) :
    ∀ {k : Nat} {e' : Env}, InsV k e e' → Promote e' S T := by
  induction h with
  | tvar hb _ ih => intro k e' hi; exact Promote.tvar (by rw [hi.getBound]; exact hb) (ih hi)
  | other hS he hwf =>
    intro k e' hi
    exact Promote.other hS (hi.wfEnv_iff.2 he) (by rw [hi.wfTyp_eq]; exact hwf)

theorem Promote.strengthen {e' : Env} {S T : Typ} (h : Promote e' S T) :
    ∀ {k : Nat} {e : Env}, InsV k e e' → Promote e S T := by
  induction h with
  | tvar hb _ ih => intro k e hi; exact Promote.tvar (by rw [← hi.getBound]; exact hb) (ih hi)
  | other hS he hwf =>
    intro k e hi
    exact Promote.other hS (hi.wfEnv_iff.1 he) (by rw [← hi.wfTyp_eq]; exact hwf)

theorem Typed.weakenV {e : Env} {t : Term} {T : Typ} (h : Typed e t T) :
    ∀ {k : Nat} {e' : Env}, InsV k e e' → Typed e' (shift (k : Int) t) T := by
  induction h with
  | @var e x T he hx =>
    intro k e' hi
    rw [shift_var]
    split
    · rename_i hk; exact Typed.var (hi.wfEnv_iff.2 he) (by rw [hi.getVar_ge hk]; exact hx)
    · rename_i hk; exact Typed.var (hi.wfEnv_iff.2 he) (by rw [hi.getVar_lt (by omega)]; exact hx)
  | abs _ ih => intro k e' hi; rw [shift_abs]; exact Typed.abs (ih (InsV.var _ hi))
  | app _ hp _ hs ih1 ih2 =>
    intro k e' hi
    exact Typed.app (ih1 hi) (hp.weakenV hi) (ih2 hi) (hs.weakenV hi)
  | tabs _ ih => intro k e' hi; exact Typed.tabs (ih (InsV.bound _ hi))
  | tapp _ hp hs ih =>
    intro k e' hi
    exact Typed.tapp (ih hi) (hp.weakenV hi) (hs.weakenV hi)

end SystemF.Lib
