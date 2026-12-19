import EtnaLean.SystemF.Claims.tshift_tvar_all.Basic
import EtnaLean.SystemF.Variants.SpecSf
/-!
# SystemF/tshift_tvar_all: where the buggy and the base code agree

**The mutated helper, exactly** (`tshift_eq_iff`): `Sb.tshift c T = Sf.tshift c T` iff
`tfa c T`, i.e. every type variable of `T` under `d` of `T`'s own quantifiers has index `≥ c + d`
(none is bound inside `T`, none is below the cutoff).

**A clean sufficient condition** `shiftSafe t = typesTfa t && redexArgsTfa t` (a pure input
condition):
- `typesTfa t`: no type written in `t` (annotation, `Λ` bound, type argument) uses a variable bound
  by one of its own quantifiers;
- `redexArgsTfa t`: no β-redex argument `a` of `t` has a type that uses a `Λ` of `a` itself
  (`termTfa 0 a`).
Under `typesTfa` the checker agrees on every environment whose types are `tfa 0`
(`getTyp_agree`): it only calls `tshift 0` on such types. Under `shiftSafe` the step agrees as well
(`pstep_agree`): `subst` calls `shiftTyp 0` only on (stepped) redex arguments, and `substTyp` /
`tsubst` call `tshift 0` only on `tfa 0` type arguments. The base step keeps both conditions
(`termTfa_sfRed`, `typesTfa_sfRed`), so the reduct is checked alike as well, and the whole property
agrees (`prop_eq_of_shiftSafe`).
-/

namespace SystemF.Claims.tshift_tvar_all
open SystemF Typ Term Env

/-! ## The condition -/

/-- Every type variable of `T` under `d` of `T`'s quantifiers has index `≥ c + d`. -/
def tfa : Nat → Typ → Bool
  | _, Top => true
  | c, TVar y => decide (c ≤ y)
  | c, Arr a b => tfa c a && tfa c b
  | c, All a b => tfa c a && tfa (c + 1) b

/-- Every type of `t` under `k` of `t`'s `Λ`s is `tfa (c + k)`: no type in `t` uses a variable
bound inside `t` (by a `Λ` or by a quantifier of the type itself), nor one below `c`. -/
def termTfa : Nat → Term → Bool
  | _, Var _ => true
  | c, Abs ty t => tfa c ty && termTfa c t
  | c, App t1 t2 => termTfa c t1 && termTfa c t2
  | c, TAbs ty t => tfa c ty && termTfa (c + 1) t
  | c, TApp t ty => termTfa c t && tfa c ty

/-- Every type written in `t` is `tfa 0`: none uses a variable bound by its own quantifiers. -/
def typesTfa : Term → Bool
  | Var _ => true
  | Abs ty t => tfa 0 ty && typesTfa t
  | App t1 t2 => typesTfa t1 && typesTfa t2
  | TAbs ty t => tfa 0 ty && typesTfa t
  | TApp t ty => typesTfa t && tfa 0 ty

/-- Every β-redex argument `a` of `t` has `termTfa 0 a`. -/
def redexArgsTfa : Term → Bool
  | Var _ => true
  | Abs _ t => redexArgsTfa t
  | App t1 t2 =>
    (match t1 with
     | Abs _ _ => termTfa 0 t2
     | _ => true) && redexArgsTfa t1 && redexArgsTfa t2
  | TAbs _ t => redexArgsTfa t
  | TApp t _ => redexArgsTfa t

/-- The clean sufficient condition for the fix to change nothing. -/
def shiftSafe (t : Term) : Bool := typesTfa t && redexArgsTfa t

/-- Every type in the environment is `tfa 0`. -/
def envTfa : Env → Bool
  | .Empty => true
  | EVar e ty => tfa 0 ty && envTfa e
  | EBound e ty => tfa 0 ty && envTfa e

/-- Every quantifier bound inside `T` is `tfa 0`. Weaker than `tfa c T` (`bTfa_of_tfa`): the
checker computes types like `∀<:A. X → X` (from `ΛX<:A. λx:X. x`) whose body uses its own
quantifier, but it only ever shifts environment entries, i.e. annotations and the bounds of
quantifiers. -/
def bTfa : Typ → Bool
  | Top => true
  | TVar _ => true
  | Arr a b => bTfa a && bTfa b
  | All a b => tfa 0 a && bTfa a && bTfa b

/-! ## `tfa` and the base code's `tshift` / `tsubst` -/

theorem tfa_mono {c c' : Nat} (h : c ≤ c') {T : Typ} (hT : tfa c' T = true) : tfa c T = true := by
  induction T generalizing c c' with
  | Top => rfl
  | TVar y => simp [tfa] at hT ⊢; omega
  | Arr a b iha ihb => simp only [tfa, Bool.and_eq_true] at hT ⊢; exact ⟨iha h hT.1, ihb h hT.2⟩
  | All a b iha ihb =>
    simp only [tfa, Bool.and_eq_true] at hT ⊢; exact ⟨iha h hT.1, ihb (by omega) hT.2⟩

theorem tfa_sf_tshift {c : Nat} {T : Typ} (hT : tfa c T = true) (d : Nat) :
    tfa c (Sf.tshift d T) = true := by
  induction T generalizing c d with
  | Top => rfl
  | TVar y =>
    simp only [tfa, decide_eq_true_eq] at hT; simp only [Impl.tshift]; split <;> simp [tfa] <;> omega
  | Arr a b iha ihb =>
    simp only [tfa, Bool.and_eq_true] at hT; simp [Impl.tshift, tfa, iha hT.1, ihb hT.2]
  | All a b iha ihb =>
    simp only [tfa, Bool.and_eq_true] at hT; simp [Impl.tshift, tfa, iha hT.1, ihb hT.2]

/-- When the cutoff is at most `c`, the base `tshift` moves every variable of a `tfa c` type. -/
theorem tfa_sf_tshift_succ {c d : Nat} {T : Typ} (hT : tfa c T = true) (hd : d ≤ c) :
    tfa (c + 1) (Sf.tshift d T) = true := by
  induction T generalizing c d with
  | Top => rfl
  | TVar y =>
    simp only [tfa, decide_eq_true_eq] at hT; simp only [Impl.tshift]; split <;> simp [tfa] <;> omega
  | Arr a b iha ihb =>
    simp only [tfa, Bool.and_eq_true] at hT; simp [Impl.tshift, tfa, iha hT.1 hd, ihb hT.2 hd]
  | All a b iha ihb =>
    simp only [tfa, Bool.and_eq_true] at hT
    simp [Impl.tshift, tfa, iha hT.1 hd, ihb hT.2 (by omega : 1 + d ≤ c + 1)]

theorem tfa_sf_tsubst {c x : Nat} {T S : Typ} (hT : tfa c T = true) (hS : tfa c S = true)
    (hx : c ≤ x) : tfa c (Sf.tsubst T x S) = true := by
  induction T generalizing c x S with
  | Top => rfl
  | TVar y =>
    simp only [tfa, decide_eq_true_eq] at hT; simp only [Impl.tsubst]
    split
    · simp [tfa]; omega
    · split
      · exact hS
      · simp [tfa]; omega
  | Arr a b iha ihb =>
    simp only [tfa, Bool.and_eq_true] at hT; simp [Impl.tsubst, tfa, iha hT.1 hS hx, ihb hT.2 hS hx]
  | All a b iha ihb =>
    simp only [tfa, Bool.and_eq_true] at hT
    simp [Impl.tsubst, tfa, iha hT.1 hS hx,
      ihb hT.2 (tfa_sf_tshift_succ hS (Nat.zero_le c)) (by omega : c + 1 ≤ 1 + x)]

/-- A `tfa (c+1)` type never meets the substituted variable `x ≤ c`; only its indices drop. -/
theorem tfa_sf_tsubst_above {c x : Nat} {T : Typ} (hT : tfa (c + 1) T = true) (hx : x ≤ c)
    (S : Typ) : tfa c (Sf.tsubst T x S) = true := by
  induction T generalizing c x S with
  | Top => rfl
  | TVar y =>
    simp only [tfa, decide_eq_true_eq] at hT; simp only [Impl.tsubst]
    split
    · omega
    · split
      · omega
      · simp [tfa]; omega
  | Arr a b iha ihb =>
    simp only [tfa, Bool.and_eq_true] at hT; simp [Impl.tsubst, tfa, iha hT.1 hx, ihb hT.2 hx]
  | All a b iha ihb =>
    simp only [tfa, Bool.and_eq_true] at hT
    simp [Impl.tsubst, tfa, iha hT.1 hx, ihb hT.2 (by omega : 1 + x ≤ c + 1)]

theorem bTfa_of_tfa {c : Nat} {T : Typ} (h : tfa c T = true) : bTfa T = true := by
  induction T generalizing c with
  | Top => rfl
  | TVar _ => rfl
  | Arr a b iha ihb => simp only [tfa, Bool.and_eq_true] at h; simp [bTfa, iha h.1, ihb h.2]
  | All a b iha ihb =>
    simp only [tfa, Bool.and_eq_true] at h
    simp [bTfa, iha h.1, ihb h.2, tfa_mono (Nat.zero_le c) h.1]

theorem bTfa_sf_tsubst {T S : Typ} (hT : bTfa T = true) (hS : tfa 0 S = true) (x : Nat) :
    bTfa (Sf.tsubst T x S) = true := by
  induction T generalizing x S with
  | Top => rfl
  | TVar y =>
    simp only [Impl.tsubst]
    split
    · rfl
    · split
      · exact bTfa_of_tfa hS
      · rfl
  | Arr a b iha ihb =>
    simp only [bTfa, Bool.and_eq_true] at hT; simp [Impl.tsubst, bTfa, iha hT.1 hS, ihb hT.2 hS]
  | All a b iha ihb =>
    simp only [bTfa, Bool.and_eq_true] at hT
    simp [Impl.tsubst, bTfa, iha hT.1.2 hS, ihb hT.2 (tfa_sf_tshift hS 0),
      tfa_sf_tsubst hT.1.1 hS (Nat.zero_le x)]

/-! ## The mutated helper -/

/-- **The mutated helper, exactly.** -/
theorem tshift_eq_iff (c : Nat) (T : Typ) : Sb.tshift c T = Sf.tshift c T ↔ tfa c T = true := by
  induction T generalizing c with
  | Top => simp [Sb_tshift_tvar_all.tshift, Impl.tshift, tfa]
  | TVar y =>
    simp only [Sb_tshift_tvar_all.tshift, Impl.tshift, tfa, decide_eq_true_eq]
    split <;> simp_all <;> omega
  | Arr a b iha ihb => simp [Sb_tshift_tvar_all.tshift, Impl.tshift, tfa, iha, ihb]
  | All a b iha ihb => simp [Sb_tshift_tvar_all.tshift, Impl.tshift, tfa, iha, ihb, Nat.add_comm 1 c]

theorem tshift_agree {c : Nat} {T : Typ} (h : tfa c T = true) : Sb.tshift c T = Sf.tshift c T :=
  (tshift_eq_iff c T).mpr h

theorem tsubst_agree (T : Typ) : ∀ (x : Nat) (S : Typ), tfa 0 S = true →
    Sb.tsubst T x S = Sf.tsubst T x S := by
  induction T with
  | Top => intro x S _; rfl
  | TVar y => intro x S _; simp [Sb_tshift_tvar_all.tsubst, Impl.tsubst]
  | Arr a b iha ihb => intro x S hS; simp [Sb_tshift_tvar_all.tsubst, Impl.tsubst, iha x S hS, ihb x S hS]
  | All a b iha ihb =>
    intro x S hS
    simp [Sb_tshift_tvar_all.tsubst, Impl.tsubst, iha x S hS, tshift_agree hS,
      ihb _ _ (tfa_sf_tshift hS 0)]

/-! ## Terms: shifting and substitution -/

theorem shift_eq : Sb.shift = Sf.shift := by
  funext x t
  induction t generalizing x <;> simp [Sb_tshift_tvar_all.shift, Impl.shift, *]

theorem substTyp_agree (t : Term) : ∀ (x : Nat) (S : Typ), tfa 0 S = true →
    Sb.substTyp t x S = Sf.substTyp t x S := by
  induction t with
  | Var _ => intro x S _; rfl
  | Abs ty t ih =>
    intro x S hS
    simp [Sb_tshift_tvar_all.substTyp, Impl.substTyp, tsubst_agree _ x S hS, ih x S hS]
  | App t1 t2 ih1 ih2 =>
    intro x S hS; simp [Sb_tshift_tvar_all.substTyp, Impl.substTyp, ih1 x S hS, ih2 x S hS]
  | TAbs ty t ih =>
    intro x S hS
    simp [Sb_tshift_tvar_all.substTyp, Impl.substTyp, tsubst_agree _ x S hS, tshift_agree hS,
      ih _ _ (tfa_sf_tshift hS 0)]
  | TApp t ty ih =>
    intro x S hS
    simp [Sb_tshift_tvar_all.substTyp, Impl.substTyp, tsubst_agree _ x S hS, ih x S hS]

theorem shiftTyp_agree (t : Term) : ∀ (c : Nat), termTfa c t = true →
    Sb.shiftTyp c t = Sf.shiftTyp c t := by
  induction t with
  | Var _ => intro c _; rfl
  | Abs ty t ih =>
    intro c h; simp only [termTfa, Bool.and_eq_true] at h
    simp [Sb_tshift_tvar_all.shiftTyp, Impl.shiftTyp, tshift_agree h.1, ih c h.2]
  | App t1 t2 ih1 ih2 =>
    intro c h; simp only [termTfa, Bool.and_eq_true] at h
    simp [Sb_tshift_tvar_all.shiftTyp, Impl.shiftTyp, ih1 c h.1, ih2 c h.2]
  | TAbs ty t ih =>
    intro c h; simp only [termTfa, Bool.and_eq_true] at h
    simp [Sb_tshift_tvar_all.shiftTyp, Impl.shiftTyp, tshift_agree h.1, Nat.add_comm 1 c, ih _ h.2]
  | TApp t ty ih =>
    intro c h; simp only [termTfa, Bool.and_eq_true] at h
    simp [Sb_tshift_tvar_all.shiftTyp, Impl.shiftTyp, tshift_agree h.2, ih c h.1]

@[simp] theorem termTfa_sf_shift (t : Term) : ∀ (c : Nat) (x : Int),
    termTfa c (Sf.shift x t) = termTfa c t := by
  induction t with
  | Var _ => intro c x; simp only [Impl.shift]; split <;> rfl
  | _ => intro c x; simp [Impl.shift, termTfa, *]

theorem termTfa_mono {c c' : Nat} (h : c ≤ c') {t : Term} (ht : termTfa c' t = true) :
    termTfa c t = true := by
  induction t generalizing c c' with
  | Var _ => rfl
  | Abs ty t ih =>
    simp only [termTfa, Bool.and_eq_true] at ht ⊢; exact ⟨tfa_mono h ht.1, ih h ht.2⟩
  | App t1 t2 ih1 ih2 =>
    simp only [termTfa, Bool.and_eq_true] at ht ⊢; exact ⟨ih1 h ht.1, ih2 h ht.2⟩
  | TAbs ty t ih =>
    simp only [termTfa, Bool.and_eq_true] at ht ⊢; exact ⟨tfa_mono h ht.1, ih (by omega) ht.2⟩
  | TApp t ty ih =>
    simp only [termTfa, Bool.and_eq_true] at ht ⊢; exact ⟨ih h ht.1, tfa_mono h ht.2⟩

theorem termTfa_sf_shiftTyp_succ (t : Term) : ∀ (c d : Nat), termTfa c t = true → d ≤ c →
    termTfa (c + 1) (Sf.shiftTyp d t) = true := by
  induction t with
  | Var _ => intro c d _ _; rfl
  | Abs ty t ih =>
    intro c d h hd; simp only [termTfa, Bool.and_eq_true] at h
    simp [Impl.shiftTyp, termTfa, tfa_sf_tshift_succ h.1 hd, ih c d h.2 hd]
  | App t1 t2 ih1 ih2 =>
    intro c d h hd; simp only [termTfa, Bool.and_eq_true] at h
    simp [Impl.shiftTyp, termTfa, ih1 c d h.1 hd, ih2 c d h.2 hd]
  | TAbs ty t ih =>
    intro c d h hd; simp only [termTfa, Bool.and_eq_true] at h
    simp [Impl.shiftTyp, termTfa, tfa_sf_tshift_succ h.1 hd, ih (c + 1) (1 + d) h.2 (by omega)]
  | TApp t ty ih =>
    intro c d h hd; simp only [termTfa, Bool.and_eq_true] at h
    simp [Impl.shiftTyp, termTfa, tfa_sf_tshift_succ h.2 hd, ih c d h.1 hd]

theorem subst_agree (f : Term) : ∀ (x : Nat) (a : Term), termTfa 0 a = true →
    Sb.subst f x a = Sf.subst f x a := by
  induction f with
  | Var _ => intro x a _; simp [Sb_tshift_tvar_all.subst, Impl.subst]
  | Abs ty t ih =>
    intro x a ha
    simp [Sb_tshift_tvar_all.subst, Impl.subst, shift_eq, ih (1 + x) (Sf.shift 0 a) (by simpa using ha)]
  | App t1 t2 ih1 ih2 => intro x a ha; simp [Sb_tshift_tvar_all.subst, Impl.subst, ih1 x a ha, ih2 x a ha]
  | TAbs ty t ih =>
    intro x a ha
    simp [Sb_tshift_tvar_all.subst, Impl.subst, shiftTyp_agree a 0 ha,
      ih _ _ (termTfa_mono (Nat.zero_le 1) (termTfa_sf_shiftTyp_succ a 0 0 ha (Nat.le_refl 0)))]
  | TApp t ty ih => intro x a ha; simp [Sb_tshift_tvar_all.subst, Impl.subst, ih x a ha]

theorem termTfa_sf_subst (f : Term) : ∀ (c x : Nat) (a : Term), termTfa c f = true →
    termTfa c a = true → termTfa c (Sf.subst f x a) = true := by
  induction f with
  | Var y =>
    intro c x a _ ha; simp only [Impl.subst]
    split
    · rfl
    · split
      · exact ha
      · rfl
  | Abs ty t ih =>
    intro c x a hf ha; simp only [termTfa, Bool.and_eq_true] at hf
    simp [Impl.subst, termTfa, hf.1, ih c (1 + x) (Sf.shift 0 a) hf.2 (by simpa using ha)]
  | App t1 t2 ih1 ih2 =>
    intro c x a hf ha; simp only [termTfa, Bool.and_eq_true] at hf
    simp [Impl.subst, termTfa, ih1 _ _ _ hf.1 ha, ih2 _ _ _ hf.2 ha]
  | TAbs ty t ih =>
    intro c x a hf ha; simp only [termTfa, Bool.and_eq_true] at hf
    simp [Impl.subst, termTfa, hf.1, ih _ _ _ hf.2 (termTfa_sf_shiftTyp_succ a c 0 ha (Nat.zero_le c))]
  | TApp t ty ih =>
    intro c x a hf ha; simp only [termTfa, Bool.and_eq_true] at hf
    simp [Impl.subst, termTfa, hf.2, ih _ _ _ hf.1 ha]

theorem termTfa_sf_substTyp (t : Term) : ∀ (c x : Nat) (S : Typ), termTfa (c + 1) t = true →
    x ≤ c → termTfa c (Sf.substTyp t x S) = true := by
  induction t with
  | Var _ => intro _ _ _ _ _; rfl
  | Abs ty t ih =>
    intro c x S h hx; simp only [termTfa, Bool.and_eq_true] at h
    simp [Impl.substTyp, termTfa, tfa_sf_tsubst_above h.1 hx, ih c x S h.2 hx]
  | App t1 t2 ih1 ih2 =>
    intro c x S h hx; simp only [termTfa, Bool.and_eq_true] at h
    simp [Impl.substTyp, termTfa, ih1 c x S h.1 hx, ih2 c x S h.2 hx]
  | TAbs ty t ih =>
    intro c x S h hx; simp only [termTfa, Bool.and_eq_true] at h
    simp [Impl.substTyp, termTfa, tfa_sf_tsubst_above h.1 hx, ih (c + 1) (1 + x) _ h.2 (by omega)]
  | TApp t ty ih =>
    intro c x S h hx; simp only [termTfa, Bool.and_eq_true] at h
    simp [Impl.substTyp, termTfa, tfa_sf_tsubst_above h.2 hx, ih c x S h.1 hx]

theorem typesTfa_sf_shiftTyp (t : Term) : ∀ (d : Nat), typesTfa t = true →
    typesTfa (Sf.shiftTyp d t) = true := by
  induction t with
  | Var _ => intro _ _; rfl
  | _ =>
    intro d h; simp only [typesTfa, Bool.and_eq_true] at h
    simp_all [Impl.shiftTyp, typesTfa, tfa_sf_tshift]

@[simp] theorem typesTfa_sf_shift (t : Term) : ∀ (x : Int), typesTfa (Sf.shift x t) = typesTfa t := by
  induction t with
  | Var _ => intro x; simp only [Impl.shift]; split <;> rfl
  | _ => intro x; simp [Impl.shift, typesTfa, *]

theorem typesTfa_sf_subst (f : Term) : ∀ (x : Nat) (a : Term), typesTfa f = true →
    typesTfa a = true → typesTfa (Sf.subst f x a) = true := by
  induction f with
  | Var y =>
    intro x a _ ha; simp only [Impl.subst]
    split
    · rfl
    · split
      · exact ha
      · rfl
  | TAbs ty t ih =>
    intro x a hf ha; simp only [typesTfa, Bool.and_eq_true] at hf
    simp [Impl.subst, typesTfa, hf.1, ih _ _ hf.2 (typesTfa_sf_shiftTyp a 0 ha)]
  | _ =>
    intro x a hf ha; simp only [typesTfa, Bool.and_eq_true] at hf
    simp_all [Impl.subst, typesTfa]

theorem typesTfa_sf_substTyp (t : Term) : ∀ (x : Nat) (S : Typ), typesTfa t = true →
    tfa 0 S = true → typesTfa (Sf.substTyp t x S) = true := by
  induction t with
  | Var _ => intro _ _ _ _; rfl
  | TAbs ty t ih =>
    intro x S h hS; simp only [typesTfa, Bool.and_eq_true] at h
    simp [Impl.substTyp, typesTfa, tfa_sf_tsubst h.1 hS (Nat.zero_le x),
      ih _ _ h.2 (tfa_sf_tshift hS 0)]
  | _ =>
    intro x S h hS; simp only [typesTfa, Bool.and_eq_true] at h
    simp_all [Impl.substTyp, typesTfa, tfa_sf_tsubst]

/-! ## The base `pstep` -/

/-- The base parallel reduct of `t`, or `t`. -/
def sfRed (t : Term) : Term := Sf.fromMaybe t (Sf.pstep t)

@[simp] theorem sf_fromMaybe_none (t : Term) : Sf.fromMaybe t none = t := rfl
@[simp] theorem sf_fromMaybe_some (t t' : Term) : Sf.fromMaybe t (some t') = t' := rfl

@[simp] theorem sfRed_var (j : Nat) : sfRed (Var j) = Var j := by
  simp [sfRed, Impl.pstep]

@[simp] theorem sfRed_abs (ty : Typ) (t : Term) : sfRed (Abs ty t) = Abs ty (sfRed t) := by
  simp only [sfRed]; rw [Impl.pstep.eq_1]; cases Impl.pstep t <;> rfl

@[simp] theorem sfRed_tabs (ty : Typ) (t : Term) : sfRed (TAbs ty t) = TAbs ty (sfRed t) := by
  simp only [sfRed]; rw [Impl.pstep.eq_4]; cases Impl.pstep t <;> rfl

theorem sfRed_app {t1 : Term} (t2 : Term) (h : ∀ a b, t1 ≠ Abs a b) :
    sfRed (App t1 t2) = App (sfRed t1) (sfRed t2) := by
  simp only [sfRed]; rw [Impl.pstep.eq_3 _ _ (fun a b hab => h a b hab)]
  cases Impl.pstep t1 <;> cases Impl.pstep t2 <;> rfl

theorem sfRed_tapp {t : Term} (S : Typ) (h : ∀ a b, t ≠ TAbs a b) :
    sfRed (TApp t S) = TApp (sfRed t) S := by
  simp only [sfRed]; rw [Impl.pstep.eq_6 _ _ (fun a b hab => h a b hab)]
  cases Impl.pstep t <;> rfl

theorem sfRed_beta (ty : Typ) (f a : Term) : sfRed (App (Abs ty f) a) = Sf.subst (sfRed f) 0 (sfRed a) := by
  simp only [sfRed]; rw [Impl.pstep.eq_2]; rfl

theorem sfRed_tbeta (B : Typ) (t : Term) (S : Typ) :
    sfRed (TApp (TAbs B t) S) = Sf.substTyp (sfRed t) 0 S := by
  simp only [sfRed]; rw [Impl.pstep.eq_5]; rfl

/-- Base stepping keeps `termTfa c`. -/
theorem termTfa_sfRed (t : Term) : ∀ c, termTfa c t = true → termTfa c (sfRed t) = true := by
  induction t with
  | Var _ => intro c h; simpa using h
  | Abs ty t ih =>
    intro c h; simp only [termTfa, Bool.and_eq_true] at h; simp [termTfa, h.1, ih c h.2]
  | TAbs ty t ih =>
    intro c h; simp only [termTfa, Bool.and_eq_true] at h; simp [termTfa, h.1, ih _ h.2]
  | App t1 t2 ih1 ih2 =>
    intro c h; simp only [termTfa, Bool.and_eq_true] at h
    by_cases habs : ∃ a b, t1 = Abs a b
    · obtain ⟨T, f, rfl⟩ := habs
      have hf := ih1 c h.1
      simp only [sfRed_abs, termTfa, Bool.and_eq_true] at hf
      rw [sfRed_beta]; exact termTfa_sf_subst _ c 0 _ hf.2 (ih2 c h.2)
    · rw [sfRed_app _ (fun a b hab => habs ⟨a, b, hab⟩)]; simp [termTfa, ih1 c h.1, ih2 c h.2]
  | TApp t S ih =>
    intro c h; simp only [termTfa, Bool.and_eq_true] at h
    by_cases habs : ∃ a b, t = TAbs a b
    · obtain ⟨B, b, rfl⟩ := habs
      have hb := ih c h.1
      simp only [sfRed_tabs, termTfa, Bool.and_eq_true] at hb
      rw [sfRed_tbeta]; exact termTfa_sf_substTyp _ c 0 S hb.2 (Nat.zero_le c)
    · rw [sfRed_tapp _ (fun a b hab => habs ⟨a, b, hab⟩)]; simp [termTfa, ih c h.1, h.2]

/-- Base stepping keeps `typesTfa`. -/
theorem typesTfa_sfRed (t : Term) : typesTfa t = true → typesTfa (sfRed t) = true := by
  induction t with
  | Var _ => intro h; simpa using h
  | Abs ty t ih =>
    intro h; simp only [typesTfa, Bool.and_eq_true] at h; simp [typesTfa, h.1, ih h.2]
  | TAbs ty t ih =>
    intro h; simp only [typesTfa, Bool.and_eq_true] at h; simp [typesTfa, h.1, ih h.2]
  | App t1 t2 ih1 ih2 =>
    intro h; simp only [typesTfa, Bool.and_eq_true] at h
    by_cases habs : ∃ a b, t1 = Abs a b
    · obtain ⟨T, f, rfl⟩ := habs
      have hf := ih1 h.1
      simp only [sfRed_abs, typesTfa, Bool.and_eq_true] at hf
      rw [sfRed_beta]; exact typesTfa_sf_subst _ 0 _ hf.2 (ih2 h.2)
    · rw [sfRed_app _ (fun a b hab => habs ⟨a, b, hab⟩)]; simp [typesTfa, ih1 h.1, ih2 h.2]
  | TApp t S ih =>
    intro h; simp only [typesTfa, Bool.and_eq_true] at h
    by_cases habs : ∃ a b, t = TAbs a b
    · obtain ⟨B, b, rfl⟩ := habs
      have hb := ih h.1
      simp only [sfRed_tabs, typesTfa, Bool.and_eq_true] at hb
      rw [sfRed_tbeta]; exact typesTfa_sf_substTyp _ 0 S hb.2 h.2
    · rw [sfRed_tapp _ (fun a b hab => habs ⟨a, b, hab⟩)]; simp [typesTfa, ih h.1, h.2]

theorem typesTfa_sf_pstep {t t' : Term} (h : typesTfa t = true) (hs : Sf.pstep t = some t') :
    typesTfa t' = true := by
  have := typesTfa_sfRed t h
  simpa [sfRed, hs] using this

/-! ## The step agrees -/

theorem pstep_agree (t : Term) : typesTfa t = true → redexArgsTfa t = true →
    Sb.pstep t = Sf.pstep t := by
  induction t with
  | Var _ => intro _ _; simp [Sb_tshift_tvar_all.pstep, Impl.pstep]
  | Abs ty t ih =>
    intro h1 h2; simp only [typesTfa, redexArgsTfa, Bool.and_eq_true] at h1 h2
    rw [pstep_abs, Impl.pstep.eq_1, ih h1.2 h2]; cases Impl.pstep t <;> rfl
  | TAbs ty t ih =>
    intro h1 h2; simp only [typesTfa, redexArgsTfa, Bool.and_eq_true] at h1 h2
    rw [pstep_tabs, Impl.pstep.eq_4, ih h1.2 h2]; cases Impl.pstep t <;> rfl
  | App t1 t2 ih1 ih2 =>
    intro h1 h2
    simp only [typesTfa, Bool.and_eq_true] at h1
    have e1 := ih1 h1.1 (by cases t1 <;> simp_all [redexArgsTfa])
    have e2 := ih2 h1.2 (by cases t1 <;> simp_all [redexArgsTfa])
    have r2 : red t2 = sfRed t2 := by simp only [red, sfRed, e2]; cases Impl.pstep t2 <;> rfl
    by_cases habs : ∃ a b, t1 = Abs a b
    · obtain ⟨T, f, rfl⟩ := habs
      have hr : termTfa 0 t2 = true := by simp_all [redexArgsTfa]
      have rf : red (Abs T f) = sfRed (Abs T f) := by
        simp only [red, sfRed, e1]; cases Impl.pstep (Abs T f) <;> rfl
      simp only [red_abs, sfRed_abs, Abs.injEq, true_and] at rf
      rw [pstep_beta, Impl.pstep.eq_2, rf, r2, subst_agree _ _ _ (termTfa_sfRed t2 0 hr)]; rfl
    · have hne : ∀ a b, t1 ≠ Abs a b := fun a b hab => habs ⟨a, b, hab⟩
      rw [Sb_tshift_tvar_all.pstep.eq_3 _ _ (fun a b hab => hne a b hab),
        Impl.pstep.eq_3 _ _ (fun a b hab => hne a b hab), e1, e2]
      cases Impl.pstep t1 <;> cases Impl.pstep t2 <;> rfl
  | TApp t S ih =>
    intro h1 h2
    simp only [typesTfa, redexArgsTfa, Bool.and_eq_true] at h1 h2
    have e := ih h1.1 h2
    by_cases habs : ∃ a b, t = TAbs a b
    · obtain ⟨B, b, rfl⟩ := habs
      have rb : red (TAbs B b) = sfRed (TAbs B b) := by
        simp only [red, sfRed, e]; cases Impl.pstep (TAbs B b) <;> rfl
      simp only [red_tabs, sfRed_tabs, TAbs.injEq, true_and] at rb
      rw [pstep_tbeta, Impl.pstep.eq_5, rb, substTyp_agree _ _ _ h1.2]; rfl
    · have hne : ∀ a b, t ≠ TAbs a b := fun a b hab => habs ⟨a, b, hab⟩
      rw [pstep_tapp S hne, Impl.pstep.eq_6 _ _ (fun a b hab => hne a b hab), e]
      cases Impl.pstep t <;> rfl

/-! ## The checker agrees -/

theorem getVar_agree (e : Env) (he : envTfa e = true) (x : Nat) :
    Sb.getVar e x = Sf.getVar e x ∧ ∀ T, Sf.getVar e x = some T → tfa 0 T = true := by
  induction e generalizing x with
  | Empty => simp [Sb_tshift_tvar_all.getVar, Impl.getVar]
  | EVar e ty ih =>
    simp only [envTfa, Bool.and_eq_true] at he
    cases x with
    | zero => simp [Impl.getVar, he.1]
    | succ x => simpa [Sb_tshift_tvar_all.getVar, Impl.getVar] using ih he.2 x
  | EBound e ty ih =>
    simp only [envTfa, Bool.and_eq_true] at he
    obtain ⟨h1, h2⟩ := ih he.2 x
    simp only [Sb_tshift_tvar_all.getVar, Impl.getVar, h1]
    cases hv : Impl.getVar e x with
    | none => simp
    | some T =>
      have hT := h2 T hv
      simp [tshift_agree hT, tfa_sf_tshift hT]

theorem getBound_agree (e : Env) (he : envTfa e = true) (x : Nat) :
    Sb.getBound e x = Sf.getBound e x ∧ ∀ T, Sf.getBound e x = some T → tfa 0 T = true := by
  induction e generalizing x with
  | Empty => simp [Sb_tshift_tvar_all.getBound, Impl.getBound]
  | EVar e ty ih =>
    simp only [envTfa, Bool.and_eq_true] at he
    simpa [Sb_tshift_tvar_all.getBound, Impl.getBound] using ih he.2 x
  | EBound e ty ih =>
    simp only [envTfa, Bool.and_eq_true] at he
    cases x with
    | zero => simp [Sb_tshift_tvar_all.getBound, Impl.getBound, tshift_agree he.1, tfa_sf_tshift he.1]
    | succ x =>
      obtain ⟨h1, h2⟩ := ih he.2 x
      simp only [Sb_tshift_tvar_all.getBound, Impl.getBound, h1, Nat.add_one_ne_zero, ite_false,
        Nat.add_sub_cancel]
      cases hv : Impl.getBound e x with
      | none => simp
      | some T =>
        have hT := h2 T hv
        simp [tshift_agree hT, tfa_sf_tshift hT]

theorem getBound_isSome (e : Env) (x : Nat) :
    (Sb.getBound e x).isSome = (Sf.getBound e x).isSome := by
  induction e generalizing x with
  | Empty => simp [Sb_tshift_tvar_all.getBound, Impl.getBound]
  | EVar e ty ih => simpa [Sb_tshift_tvar_all.getBound, Impl.getBound] using ih x
  | EBound e ty ih =>
    cases x with
    | zero => simp [Sb_tshift_tvar_all.getBound, Impl.getBound]
    | succ x =>
      have := ih x
      simp only [Sb_tshift_tvar_all.getBound, Impl.getBound, Nat.add_one_ne_zero, ite_false,
        Nat.add_sub_cancel]
      cases h1 : Sb_tshift_tvar_all.getBound e x <;> cases h2 : Impl.getBound e x <;> simp_all

theorem wfTyp_eq (T : Typ) : ∀ e, Sb.wfTyp e T = Sf.wfTyp e T := by
  induction T with
  | Top => intro e; rfl
  | TVar x =>
    intro e
    have := getBound_isSome e x
    simp only [Sb_tshift_tvar_all.wfTyp, Impl.wfTyp]
    cases h1 : Sb_tshift_tvar_all.getBound e x <;> cases h2 : Impl.getBound e x <;> simp_all
  | Arr a b iha ihb => intro e; simp [Sb_tshift_tvar_all.wfTyp, Impl.wfTyp, iha, ihb]
  | All a b iha ihb => intro e; simp [Sb_tshift_tvar_all.wfTyp, Impl.wfTyp, iha, ihb]

theorem wfEnv_eq (e : Env) : Sb.wfEnv e = Sf.wfEnv e := by
  induction e <;> simp [Sb_tshift_tvar_all.wfEnv, Impl.wfEnv, wfTyp_eq, *]

theorem promoteTVar_agree (n : Nat) : ∀ (e : Env) (T : Typ), envTfa e = true → bTfa T = true →
    Sb.promoteTVar n e T = Sf.promoteTVar n e T ∧
      ∀ R, Sf.promoteTVar n e T = some R → bTfa R = true := by
  induction n with
  | zero => intro e T _ _; simp [Sb_tshift_tvar_all.promoteTVar, Impl.promoteTVar]
  | succ n ih =>
    intro e T he hT
    cases T with
    | TVar x =>
      obtain ⟨h1, h2⟩ := getBound_agree e he x
      simp only [Sb_tshift_tvar_all.promoteTVar, Impl.promoteTVar, h1]
      cases hb : Impl.getBound e x with
      | none => simp
      | some B => exact ih e B he (bTfa_of_tfa (h2 B hb))
    | _ =>
      simp only [Sb_tshift_tvar_all.promoteTVar, Impl.promoteTVar, wfEnv_eq, wfTyp_eq]
      split <;> simp_all

theorem subCheck_agree (n : Nat) : ∀ (E : Env) (A B : Typ), envTfa E = true → bTfa A = true →
    bTfa B = true → Sb.subCheck n E A B = Sf.subCheck n E A B := by
  induction n with
  | zero => intro _ _ _ _ _ _; simp [Sb_tshift_tvar_all.subCheck, Impl.subCheck]
  | succ n ih =>
    intro E A B hE hA hB
    cases B with
    | Top => cases A <;> simp [Sb_tshift_tvar_all.subCheck, Impl.subCheck, wfEnv_eq, wfTyp_eq]
    | _ =>
      cases A with
      | TVar x =>
        obtain ⟨h1, h2⟩ := getBound_agree E hE x
        simp only [Sb_tshift_tvar_all.subCheck, Impl.subCheck, wfEnv_eq, wfTyp_eq, h1]
        split
        · rfl
        · cases hb : Impl.getBound E x with
          | none => rfl
          | some C => exact ih E C _ hE (bTfa_of_tfa (h2 C hb)) hB
      | Arr a b =>
        simp only [bTfa, Bool.and_eq_true] at hA
        try simp only [bTfa, Bool.and_eq_true] at hB
        simp [Sb_tshift_tvar_all.subCheck, Impl.subCheck]
        try (rw [ih E _ _ hE hB.1 hA.1, ih E _ _ hE hA.2 hB.2])
      | All a b =>
        simp only [bTfa, Bool.and_eq_true] at hA
        try simp only [bTfa, Bool.and_eq_true] at hB
        simp [Sb_tshift_tvar_all.subCheck, Impl.subCheck]
        try (rw [ih E _ _ hE hB.1.2 hA.1.2, ih (EBound E _) _ _ (by simp [envTfa, hE, hB.1.1])
          hA.2 hB.2])
      | Top => simp [Sb_tshift_tvar_all.subCheck, Impl.subCheck]

theorem getTyp_agree (n : Nat) (t : Term) : ∀ (e : Env), envTfa e = true → typesTfa t = true →
    Sb.getTyp n e t = Sf.getTyp n e t ∧ ∀ T, Sf.getTyp n e t = some T → bTfa T = true := by
  induction t with
  | Var x =>
    intro e he _
    obtain ⟨h1, h2⟩ := getVar_agree e he x
    refine ⟨by simp only [Sb_tshift_tvar_all.getTyp, Impl.getTyp, wfEnv_eq, h1], fun T hT => ?_⟩
    simp only [Impl.getTyp] at hT
    split at hT
    · exact bTfa_of_tfa (h2 T hT)
    · simp at hT
  | Abs ty t ih =>
    intro e he ht; simp only [typesTfa, Bool.and_eq_true] at ht
    obtain ⟨h1, h2⟩ := ih (EVar e ty) (by simp [envTfa, ht.1, he]) ht.2
    simp only [Sb_tshift_tvar_all.getTyp, Impl.getTyp, h1]
    cases hv : Impl.getTyp n (EVar e ty) t with
    | none => simp
    | some T => simp [bTfa, bTfa_of_tfa ht.1, h2 T hv]
  | TAbs ty t ih =>
    intro e he ht; simp only [typesTfa, Bool.and_eq_true] at ht
    obtain ⟨h1, h2⟩ := ih (EBound e ty) (by simp [envTfa, ht.1, he]) ht.2
    simp only [Sb_tshift_tvar_all.getTyp, Impl.getTyp, h1]
    cases hv : Impl.getTyp n (EBound e ty) t with
    | none => simp
    | some T => simp [bTfa, ht.1, bTfa_of_tfa ht.1, h2 T hv]
  | App t1 t2 ih1 ih2 =>
    intro e he ht; simp only [typesTfa, Bool.and_eq_true] at ht
    obtain ⟨a1, b1⟩ := ih1 e he ht.1
    obtain ⟨a2, b2⟩ := ih2 e he ht.2
    simp only [Sb_tshift_tvar_all.getTyp, Impl.getTyp, a1, a2]
    cases hv : Impl.getTyp n e t1 with
    | none => simp
    | some T1 =>
      obtain ⟨p1, p2⟩ := promoteTVar_agree n e T1 he (b1 T1 hv)
      simp only [p1]
      cases hp : Impl.promoteTVar n e T1 with
      | none => simp
      | some R =>
        have hR := p2 R hp
        cases R with
        | Arr A B =>
          simp only [bTfa, Bool.and_eq_true] at hR
          cases hw : Impl.getTyp n e t2 with
          | none => simp
          | some T2 =>
            simp only [subCheck_agree n e T2 A he (b2 T2 hw) hR.1]
            split <;> simp_all
        | _ => simp
  | TApp t S ih =>
    intro e he ht; simp only [typesTfa, Bool.and_eq_true] at ht
    obtain ⟨a1, b1⟩ := ih e he ht.1
    simp only [Sb_tshift_tvar_all.getTyp, Impl.getTyp, a1]
    cases hv : Impl.getTyp n e t with
    | none => simp
    | some T1 =>
      obtain ⟨p1, p2⟩ := promoteTVar_agree n e T1 he (b1 T1 hv)
      simp only [p1]
      cases hp : Impl.promoteTVar n e T1 with
      | none => simp
      | some R =>
        have hR := p2 R hp
        cases R with
        | All A B =>
          simp only [bTfa, Bool.and_eq_true] at hR
          simp only [subCheck_agree n e S A he (bTfa_of_tfa ht.2) hR.1.2, tsubst_agree B 0 S ht.2]
          split
          · refine ⟨trivial, fun T hT => ?_⟩
            simp only [Option.some.injEq] at hT; subst hT
            exact bTfa_sf_tsubst hR.2 ht.2 0
          · simp
        | _ => simp

/-! ## Factoring: under `shiftSafe`, the property is the base property -/

/-- **Factoring lemma.** On a `shiftSafe` input the buggy property *is* the base property: the
input's type, the reduct and the reduct's check (with the variant's own checker) all agree. -/
theorem prop_eq_of_shiftSafe (t : Term) (h : shiftSafe t = true) :
    SpecSb_tshift_tvar_all.prop_SinglePreserve t = SpecSf.prop_SinglePreserve t := by
  simp only [shiftSafe, Bool.and_eq_true] at h
  obtain ⟨g1, g2⟩ := getTyp_agree 40 t .Empty rfl h.1
  simp only [SpecSb_tshift_tvar_all.prop_SinglePreserve, SpecSf.prop_SinglePreserve,
    Spec.prop_SinglePreserve, g1, pstep_agree t h.1 h.2]
  cases hT : Impl.getTyp 40 .Empty t with
  | none => rfl
  | some T =>
    cases hs : Impl.pstep t with
    | none => rfl
    | some t' =>
      have ht' := typesTfa_sf_pstep h.1 hs
      obtain ⟨c1, c2⟩ := getTyp_agree 1000 t' .Empty rfl ht'
      simp only [SpecLibSb_tshift_tvar_all.mtypeCheck, SpecLib.mtypeCheck,
        Sb_tshift_tvar_all.typeCheck, Impl.typeCheck, c1]
      cases hT' : Impl.getTyp 1000 .Empty t' with
      | none => rfl
      | some T' => simp [subCheck_agree 1000 .Empty T' T rfl (c2 T' hT') (g2 T hT)]

/-- On a `shiftSafe` input the pair (step, input type) of the buggy code is the base pair. -/
theorem pair_eq_of_shiftSafe (t : Term) (h : shiftSafe t = true) :
    Sb.pstep t = Sf.pstep t ∧ Sb.getTyp 40 .Empty t = Sf.getTyp 40 .Empty t := by
  simp only [shiftSafe, Bool.and_eq_true] at h
  exact ⟨pstep_agree t h.1 h.2, (getTyp_agree 40 t .Empty rfl h.1).1⟩

end SystemF.Claims.tshift_tvar_all
