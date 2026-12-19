import EtnaLean.SystemF.Claims.tsubst_tvar_over_shift.Agree
/-!
# SystemF/tsubst_tvar_over_shift: subtyping fails at a witnessed inner reference

Family 1 of `member` ends with a type `U` (the redex body's type) that has a *witnessed* inner
reference (`witnessedInnerRef true [] U`). The base checker instantiates `U` correctly; the buggy one
renames the inner reference `TVar y` to `TVar (y - 1)`. `not_sub_witnessed`: the correct
instantiation is never a subtype of the buggy one, in any environment. Two facts about variables
carry it:

* `not_sub_tvar_of_lt`: `TVar x <: TVar m` fails for `m < x`, because the bound chain of a
  variable only reaches variables further out (`getBound_freeGe`);
* `not_sub_tvar_of_bound`: `TVar m <: TVar z` fails for `m ≠ z` when the bound of `m` is not a
  variable.
-/

namespace SystemF.Claims.tsubst_tvar_over_shift
open SystemF Typ Term Env

/-! ## Bound chains go outward -/

/-- Every free variable of the type (written under `l` binders) is at least `n`. -/
def freeGe (n : Nat) : Nat → Typ → Bool
  | _, Top => true
  | l, TVar v => decide (v < l) || decide (n + l ≤ v)
  | l, Arr a b => freeGe n l a && freeGe n l b
  | l, All a b => freeGe n l a && freeGe n (l + 1) b

theorem freeGe_zero (l : Nat) (T : Typ) : freeGe 0 l T = true := by
  induction T generalizing l with
  | Top => rfl
  | TVar v => simp only [freeGe, Bool.or_eq_true, decide_eq_true_eq]; omega
  | Arr a b iha ihb => simp only [freeGe, iha, ihb, Bool.and_self]
  | All a b iha ihb => simp only [freeGe, iha, ihb, Bool.and_self]

theorem freeGe_tshift {n l : Nat} {T : Typ} (h : freeGe n l T = true) :
    freeGe (n + 1) l (Impl.tshift l T) = true := by
  induction T generalizing l with
  | Top => rfl
  | TVar v =>
    simp only [freeGe, Bool.or_eq_true, decide_eq_true_eq] at h
    rw [Lib.tshift_tvar]
    split <;> simp only [freeGe, Bool.or_eq_true, decide_eq_true_eq] <;> omega
  | Arr a b iha ihb =>
    simp only [freeGe, Bool.and_eq_true] at h
    simp only [Lib.tshift_arr, freeGe, iha h.1, ihb h.2, Bool.and_self]
  | All a b iha ihb =>
    simp only [freeGe, Bool.and_eq_true] at h
    simp only [Lib.tshift_all, freeGe, iha h.1, ihb h.2, Bool.and_self]

/-- The bound of `x` mentions only variables beyond `x`. -/
theorem getBound_freeGe {e : Env} {x : Nat} {U : Typ} (h : Impl.getBound e x = some U) :
    freeGe (x + 1) 0 U = true := by
  induction e generalizing x U with
  | Empty => simp at h
  | EVar e T ih => exact ih h
  | EBound e T ih =>
    cases x with
    | zero =>
      simp only [Lib.getBound_ebound_zero, Option.some.injEq] at h
      subst h
      exact freeGe_tshift (freeGe_zero 0 T)
    | succ x =>
      simp only [Lib.getBound_ebound_succ, Option.map_eq_some_iff] at h
      obtain ⟨U', hU', rfl⟩ := h
      exact freeGe_tshift (ih hU')

theorem not_sub_tvar_of_freeGe {e : Env} {S T : Typ} (h : Lib.Sub e S T) :
    ∀ m, T = TVar m → freeGe (m + 1) 0 S = true → False := by
  induction h with
  | top => intro m hT; cases hT
  | refl =>
    intro m hT hS
    cases hT
    simp [freeGe] at hS; omega
  | @tvar e x U T hb _ ih =>
    intro m hT hS
    simp only [freeGe, Bool.or_eq_true, decide_eq_true_eq] at hS
    have hU := getBound_freeGe hb
    refine ih m hT ?_
    have : ∀ (l : Nat) (V : Typ), freeGe (x + 1) l V = true → freeGe (m + 1) l V = true := by
      intro l V hV
      induction V generalizing l with
      | Top => rfl
      | TVar v => simp only [freeGe, Bool.or_eq_true, decide_eq_true_eq] at hV ⊢; omega
      | Arr a b iha ihb =>
        simp only [freeGe, Bool.and_eq_true] at hV ⊢; exact ⟨iha l hV.1, ihb l hV.2⟩
      | All a b iha ihb =>
        simp only [freeGe, Bool.and_eq_true] at hV ⊢; exact ⟨iha l hV.1, ihb (l + 1) hV.2⟩
    exact this 0 U hU
  | arr => intro m hT; cases hT
  | all => intro m hT; cases hT

/-- `TVar x <: TVar m` fails when `m < x`. -/
theorem not_sub_tvar_of_lt {e : Env} {x m : Nat} (hm : m < x) : ¬ Lib.Sub e (TVar x) (TVar m) :=
  fun h => not_sub_tvar_of_freeGe h m rfl (by simp [freeGe]; omega)

/-- `TVar m <: TVar z` fails when `m ≠ z` and the bound of `m` is not a variable. -/
theorem not_sub_tvar_of_bound {e : Env} {m z : Nat} (hmz : m ≠ z)
    (hb : ∀ U, Impl.getBound e m = some U → ∀ v, U ≠ TVar v) : ¬ Lib.Sub e (TVar m) (TVar z) := by
  intro h
  cases h with
  | refl => exact hmz rfl
  | tvar hU hs =>
    have hne := hb _ hU
    cases hs with
    | refl => exact hne _ rfl
    | tvar => exact hne _ rfl

/-! ## Non-variable types -/

theorem nonVar_tshift {T : Typ} (h : ∀ v, T ≠ TVar v) (k : Nat) : ∀ v, Impl.tshift k T ≠ TVar v := by
  cases T with
  | TVar v => exact absurd rfl (h v)
  | _ => intro v; simp [Impl.tshift]

theorem nonVar_tsubst {T : Typ} (h : ∀ v, T ≠ TVar v) (k : Nat) (P : Typ) :
    (∀ v, Impl.tsubst T k P ≠ TVar v) ∧ (∀ v, Sb_tsubst_tvar_over_shift.tsubst T k P ≠ TVar v) := by
  cases T with
  | TVar v => exact absurd rfl (h v)
  | _ => constructor <;> intro v <;> simp [Impl.tsubst, Sb_tsubst_tvar_over_shift.tsubst]

theorem nonVarBound_some {T : Typ} (h : nonVarBound (some T) = true) : ∀ v, T ≠ TVar v := by
  intro v hv; subst hv; simp [nonVarBound] at h

/-! ## The witnessed position -/

/-- Where `bs[j]` is not a variable, the bound of `j` in `E` is not a variable either. -/
def BoundsShape (E : Env) (bs : List Typ) : Prop :=
  ∀ j, j < bs.length → nonVarBound bs[j]? = true → ∀ U, Impl.getBound E j = some U → ∀ v, U ≠ TVar v

theorem BoundsShape.nil (E : Env) : BoundsShape E [] := fun _ hj => absurd hj (Nat.not_lt_zero _)

theorem BoundsShape.cons {E : Env} {bs : List Typ} (h : BoundsShape E bs) {a a' : Typ}
    (ha : (∀ v, a ≠ TVar v) → ∀ v, a' ≠ TVar v) : BoundsShape (EBound E a') (a :: bs) := by
  intro j hj hnv U hU
  cases j with
  | zero =>
    simp only [List.getElem?_cons_zero] at hnv
    simp only [Lib.getBound_ebound_zero, Option.some.injEq] at hU
    subst hU
    exact nonVar_tshift (ha (nonVarBound_some hnv)) 0
  | succ j =>
    simp only [List.getElem?_cons_succ] at hnv
    simp only [Lib.getBound_ebound_succ, Option.map_eq_some_iff] at hU
    obtain ⟨U', hU', rfl⟩ := hU
    exact nonVar_tshift (h j (by simp at hj; omega) hnv U' hU') 0

/-- At a witnessed inner reference, the correct instantiation (`Impl.tsubst`) is not a subtype of
the buggy one (`Sb.tsubst`) at a positive position, and the reverse at a negative one; the
arrows and quantifiers above it carry this to the whole type. -/
theorem not_sub_witnessed (U : Typ) : ∀ (pos : Bool) (bs : List Typ) (E : Env) (P : Typ),
    witnessedInnerRef pos bs U = true → BoundsShape E bs →
    (pos = true → ¬ Lib.Sub E (Impl.tsubst U bs.length P)
      (Sb_tsubst_tvar_over_shift.tsubst U bs.length P)) ∧
    (pos = false → ¬ Lib.Sub E (Sb_tsubst_tvar_over_shift.tsubst U bs.length P)
      (Impl.tsubst U bs.length P)) := by
  induction U with
  | Top => intro pos bs E P h; simp [witnessedInnerRef] at h
  | TVar y =>
    intro pos bs E P h hE
    simp only [witnessedInnerRef, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hc : Impl.tsubst (TVar y) bs.length P = TVar y := by simp [Impl.tsubst, h2]
    have hb : Sb_tsubst_tvar_over_shift.tsubst (TVar y) bs.length P = TVar (y - 1) := by
      simp [Sb_tsubst_tvar_over_shift.tsubst, h2]
    rw [hc, hb]
    refine ⟨fun _ => not_sub_tvar_of_lt (by omega), fun hpos => ?_⟩
    subst hpos
    simp only [Bool.false_eq_true, false_or] at h3
    exact not_sub_tvar_of_bound (by omega) (hE (y - 1) (by omega) h3)
  | Arr a b iha ihb =>
    intro pos bs E P h hE
    simp only [witnessedInnerRef, Bool.or_eq_true] at h
    simp only [Impl.tsubst, Sb_tsubst_tvar_over_shift.tsubst]
    constructor
    · intro hpos hs
      subst hpos
      have hs := Lib.Sub.arr_arr_inv hs
      rcases h with h | h
      · exact (iha false bs E P h hE).2 rfl hs.1
      · exact (ihb true bs E P h hE).1 rfl hs.2
    · intro hpos hs
      subst hpos
      have hs := Lib.Sub.arr_arr_inv hs
      rcases h with h | h
      · exact (iha true bs E P h hE).1 rfl hs.1
      · exact (ihb false bs E P h hE).2 rfl hs.2
  | All a b iha ihb =>
    intro pos bs E P h hE
    simp only [witnessedInnerRef, Bool.or_eq_true] at h
    simp only [Impl.tsubst, Sb_tsubst_tvar_over_shift.tsubst, Bridge.tshift_eq]
    have hlen : 1 + bs.length = (a :: bs).length := by simp; omega
    rw [hlen]
    constructor
    · intro hpos hs
      subst hpos
      have hs := Lib.Sub.all_all_inv hs
      rcases h with h | h
      · exact (iha false bs E P h hE).2 rfl hs.1
      · exact (ihb true (a :: bs) _ _ h
          (hE.cons fun ha => (nonVar_tsubst ha _ P).2)).1 rfl hs.2
    · intro hpos hs
      subst hpos
      have hs := Lib.Sub.all_all_inv hs
      rcases h with h | h
      · exact (iha true bs E P h hE).1 rfl hs.1
      · exact (ihb false (a :: bs) _ _ h
          (hE.cons fun ha => (nonVar_tsubst ha _ P).1)).2 rfl hs.2

end SystemF.Claims.tsubst_tvar_over_shift
