import EtnaLean.SystemF.Claims.subst_typ_tabs_no_shift.Pred
/-!
# SystemF/subst_typ_tabs_no_shift: bug soundness (`member x → ¬ P x`)

Everything here is about the buggy code `SystemF.Sb_subst_typ_tabs_no_shift` (its `pstep` and its
type checker) and uses only its definitions; no `Lib` theorem is used. The reduct's check is
refuted at **every** fuel.

The argument (the blind author's, made precise):

* **Shifts.** `shiftBy m c T` adds `m` to the variables of `T` free above `c`. The buggy `substTyp`
  at type-binder depth `n` puts `tsubst a n ty` (= `tsubst a n (shiftBy 0 0 ty)`) into the reduct's
  annotation where the input's type, computed by the checker's (correct) `tsubst`, has
  `tsubst a n (shiftBy n 0 ty)`.
* **Rejection** (`Rej pos E C B`: `subCheck` of the correct version `C` against the buggy one `B`,
  `C` on the left when `pos`, is false at every fuel). `freeRejected_rej` / `occRejected_rej`: a
  free variable of `ty` at a position where the correct index `c` is on the left is rejected in
  any environment (`getBound` only moves to indices `> c`, `subCheck_tvar_false`); one where the
  buggy index is on the left is rejected when the environment's binder it names has a non-variable
  bound (`EnvGood`). Polarity flips at `Arr`-left and `All`-bound, as in b.
* **The body spine** (`body_rej`, by induction on the body, following `bodyHit`): the reduct is
  typed in the environment `Er` (the outer binders and the buggy body binders), the input in
  `Ein` (with the redex binder `X`), and `subCheck` walks down both types in `Es` (the input
  type's bounds). `BodyInv` relates b's binder lists `tbs` / `vbs` to these environments. Each of
  b's three rules ends in a rejected comparison: (1) at the annotation itself, (2) at the leaf
  variable (the annotation's other occurrence), (3) at the leaf type application (its result type
  is the argument, or its argument check `ty <: shiftBy n 0 ty` already fails in the reduct).
* **The outer spine** (`outer_rej`): `Abs` / `TAbs` binders are kept by `pstep` and by both types,
  and `subCheck` descends through them.
-/

namespace SystemF.Claims.subst_typ_tabs_no_shift.BS
open SystemF Typ Term Env SystemF.Sb_subst_typ_tabs_no_shift
  SystemF.SpecLibSb_subst_typ_tabs_no_shift

/-! ## Shifting by `m` above a cutoff -/

/-- `shiftBy m c T`: the variables of `T` free above `c` are raised by `m` (`tshift c` iterated). -/
def shiftBy (m c : Nat) : Typ → Typ
  | Top => Top
  | TVar i => if c ≤ i then TVar (i + m) else TVar i
  | Arr a b => Arr (shiftBy m c a) (shiftBy m c b)
  | All a b => All (shiftBy m c a) (shiftBy m (c + 1) b)

theorem shiftBy_zero (c : Nat) (T : Typ) : shiftBy 0 c T = T := by
  induction T generalizing c with
  | Top => rfl
  | TVar i => by_cases h : c ≤ i <;> simp [shiftBy, h]
  | Arr a b iha ihb => simp [shiftBy, iha, ihb]
  | All a b iha ihb => simp [shiftBy, iha, ihb]

theorem tshift_shiftBy (m c : Nat) (T : Typ) : tshift c (shiftBy m c T) = shiftBy (m + 1) c T := by
  induction T generalizing c with
  | Top => rfl
  | TVar i =>
    by_cases h : c ≤ i
    · simp only [shiftBy, h, ite_true, tshift, show c ≤ i + m by omega]
      congr 1; omega
    · simp [shiftBy, h, tshift]
  | Arr a b iha ihb => simp [shiftBy, tshift, iha, ihb]
  | All a b iha ihb => simp [shiftBy, tshift, iha, Nat.add_comm 1 c, ihb]

theorem shiftBy_tshift {k c d : Nat} (h : d ≤ c) (U : Typ) :
    shiftBy k (c + 1) (tshift d U) = tshift d (shiftBy k c U) := by
  induction U generalizing c d with
  | Top => rfl
  | TVar y =>
    by_cases h1 : d ≤ y <;> by_cases h2 : c ≤ y <;>
      simp [shiftBy, tshift, h1, h2] <;> (try split) <;> (try split) <;> simp_all <;> omega
  | Arr a b iha ihb => simp [shiftBy, tshift, iha h, ihb h]
  | All a b iha ihb =>
    simp only [shiftBy, tshift, iha h, Typ.All.injEq, true_and]
    rw [Nat.add_comm 1 d, ihb (c := c + 1) (d := d + 1) (by omega)]

/-- Shifting commutes with substitution above the cutoff. -/
theorem shiftBy_tsubst {k c x : Nat} (h : c ≤ x) (a U : Typ) :
    shiftBy k c (tsubst a x U) = tsubst (shiftBy k c a) (x + k) (shiftBy k c U) := by
  induction a generalizing c x U with
  | Top => rfl
  | TVar y =>
    by_cases h1 : y < x
    · by_cases h2 : c ≤ y
      · simp [tsubst, shiftBy, h1, h2, show y + k < x + k by omega]
      · simp [tsubst, shiftBy, h1, h2, show y < x + k by omega]
    · by_cases h2 : y = x
      · subst h2; simp [tsubst, shiftBy, h]
      · simp [tsubst, shiftBy, h1, h2, show c ≤ y - 1 by omega, show c ≤ y by omega,
          show ¬ y + k < x + k by omega]
        omega
  | Arr a b iha ihb => simp [tsubst, shiftBy, iha h, ihb h]
  | All a b iha ihb =>
    simp only [tsubst, shiftBy, iha h, Typ.All.injEq, true_and]
    rw [Nat.add_comm 1 x, ihb (c := c + 1) (x := x + 1) (by omega), ← shiftBy_tshift (Nat.zero_le c)]
    congr 1; omega

theorem nonVar_shiftBy (m c : Nat) (T : Typ) : nonVar (shiftBy m c T) = nonVar T := by
  cases T with
  | TVar i => by_cases h : c ≤ i <;> simp [shiftBy, h, nonVar]
  | _ => rfl

theorem nonVar_tshift (c : Nat) (T : Typ) : nonVar (tshift c T) = nonVar T := by
  cases T with
  | TVar i => by_cases h : c ≤ i <;> simp [tshift, h, nonVar]
  | _ => rfl

/-! ## Free type variables bounded from below, and the bound chain -/

/-- Every type variable of `T` that is free at binder depth `d` is `≥ m` once the `d` binders are
removed. -/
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

@[simp] theorem getBound_evar (e : Env) (T : Typ) (x : Nat) :
    getBound (EVar e T) x = getBound e x := by simp [getBound]

@[simp] theorem getBound_ebound_zero (e : Env) (T : Typ) :
    getBound (EBound e T) 0 = some (tshift 0 T) := by simp [getBound]

@[simp] theorem getBound_ebound_succ (e : Env) (T : Typ) (x : Nat) :
    getBound (EBound e T) (x + 1) = (getBound e x).map (tshift 0) := by
  simp only [getBound, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
  cases getBound e x <;> rfl

@[simp] theorem getVar_evar_zero (e : Env) (T : Typ) : getVar (EVar e T) 0 = some T := rfl

@[simp] theorem getVar_evar_succ (e : Env) (T : Typ) (x : Nat) :
    getVar (EVar e T) (x + 1) = getVar e x := by simp [getVar]

@[simp] theorem getVar_ebound (e : Env) (T : Typ) (x : Nat) :
    getVar (EBound e T) x = (getVar e x).map (tshift 0) := by
  simp only [getVar]
  cases getVar e x <;> rfl

/-- `getBound e y` is shifted `y + 1` times. -/
theorem getBound_fvGe : ∀ {e : Env} {y : Nat} {B : Typ}, getBound e y = some B →
    fvGe (y + 1) 0 B = true
  | .Empty, _, _, h => by simp [getBound] at h
  | EVar e _, y, B, h => by
    rw [getBound_evar] at h
    exact getBound_fvGe h
  | EBound e ty, 0, B, h => by
    simp only [getBound_ebound_zero, Option.some.injEq] at h
    subst h
    exact fvGe_tshift (fvGe_zero 0 ty)
  | EBound e ty, y + 1, B, h => by
    rw [getBound_ebound_succ] at h
    cases hb : getBound e y with
    | none => simp [hb] at h
    | some B0 =>
      simp only [hb, Option.map_some, Option.some.injEq] at h
      subst h
      exact fvGe_tshift (getBound_fvGe hb)

/-- A type whose free variables are all `≥ m` is never a subtype of `TVar i` with `i < m`, whatever
the fuel and the environment. -/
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

/-- A non-variable is never a subtype of a type variable. -/
theorem subCheck_nonVar_tvar {B : Typ} (hB : nonVar B = true) (f : Nat) (e : Env) (c : Nat) :
    subCheck f e B (TVar c) = false := by
  cases f with
  | zero => simp [subCheck]
  | succ f =>
    cases B with
    | TVar _ => simp [nonVar] at hB
    | _ => rfl

/-! ## Rejection along aligned types -/

/-- The environment `E` gives a non-variable bound to the variable `j + off` whenever the flag `j`
of `fl` is set (`off`: binders inside the compared types). -/
def EnvGood (fl : List Bool) (E : Env) (off : Nat) : Prop :=
  ∀ j, fl.getD j false = true → ∃ B, getBound E (j + off) = some B ∧ nonVar B = true

theorem EnvGood.nil (E : Env) (off : Nat) : EnvGood [] E off := by
  intro j hj; simp at hj

theorem EnvGood.ebound {fl : List Bool} {E : Env} {off : Nat} (h : EnvGood fl E off) (T : Typ) :
    EnvGood fl (EBound E T) (off + 1) := by
  intro j hj
  obtain ⟨B, hB, hn⟩ := h j hj
  refine ⟨tshift 0 B, ?_, by rw [nonVar_tshift]; exact hn⟩
  rw [show j + (off + 1) = (j + off) + 1 by omega, getBound_ebound_succ, hB]
  rfl

theorem EnvGood.evar {fl : List Bool} {E : Env} {off : Nat} (h : EnvGood fl E off) (T : Typ) :
    EnvGood fl (EVar E T) off := by
  intro j hj
  simpa using h j hj

theorem EnvGood.push {fl : List Bool} {E : Env} (h : EnvGood fl E 0) {b : Bool} {B : Typ}
    (hb : b = true → nonVar B = true) : EnvGood (b :: fl) (EBound E B) 0 := by
  intro j hj
  cases j with
  | zero =>
    simp only [List.getD_cons_zero] at hj
    exact ⟨tshift 0 B, by simp, by rw [nonVar_tshift]; exact hb hj⟩
  | succ j =>
    simp only [List.getD_cons_succ] at hj
    obtain ⟨B', hB', hn⟩ := h j hj
    simp only [Nat.add_zero] at hB'
    exact ⟨tshift 0 B', by simp [hB'], by rw [nonVar_tshift]; exact hn⟩

/-- `subCheck` of the correct version `C` against the buggy version `B` (`C` on the left when
`pos`) is false at every fuel in `E`. -/
def Rej (pos : Bool) (E : Env) (C B : Typ) : Prop :=
  ∀ f, subCheck f E (cond pos C B) (cond pos B C) = false

theorem Rej.arrL {pos : Bool} {E : Env} {c1 b1 : Typ} (h : Rej (!pos) E c1 b1) (c2 b2 : Typ) :
    Rej pos E (Arr c1 c2) (Arr b1 b2) := by
  intro f
  cases f with
  | zero => simp [subCheck]
  | succ f =>
    have := h f
    cases pos <;> simp only [cond, Bool.not_true, Bool.not_false] at this ⊢ <;>
      rw [subCheck.eq_4, this, Bool.false_and]

theorem Rej.arrR {pos : Bool} {E : Env} {c2 b2 : Typ} (h : Rej pos E c2 b2) (c1 b1 : Typ) :
    Rej pos E (Arr c1 c2) (Arr b1 b2) := by
  intro f
  cases f with
  | zero => simp [subCheck]
  | succ f =>
    have := h f
    cases pos <;> simp only [cond] at this ⊢ <;> rw [subCheck.eq_4, this, Bool.and_false]

theorem Rej.allL {pos : Bool} {E : Env} {c1 b1 : Typ} (h : Rej (!pos) E c1 b1) (c2 b2 : Typ) :
    Rej pos E (All c1 c2) (All b1 b2) := by
  intro f
  cases f with
  | zero => simp [subCheck]
  | succ f =>
    have := h f
    cases pos <;> simp only [cond, Bool.not_true, Bool.not_false] at this ⊢ <;>
      rw [subCheck.eq_5, this, Bool.false_and]

theorem Rej.allR {pos : Bool} {E : Env} {c2 b2 : Typ} (h : ∀ T, Rej pos (EBound E T) c2 b2)
    (c1 b1 : Typ) : Rej pos E (All c1 c2) (All b1 b2) := by
  intro f
  cases f with
  | zero => simp [subCheck]
  | succ f =>
    cases pos
    · have := h c1 f
      simp only [cond] at this ⊢
      rw [subCheck.eq_5, this, Bool.and_false]
    · have := h b1 f
      simp only [cond] at this ⊢
      rw [subCheck.eq_5, this, Bool.and_false]

section
variable (fl : List Bool)

/-- A free variable of `ty` rejected at polarity `pos` (`freeRejected`) makes the correct version
`shiftBy (mb + d) k ty` and the buggy version `shiftBy mb k ty` (`d ≥ 1`) fail. -/
theorem freeRejected_rej : ∀ (ty : Typ) (pos : Bool) (k mb d : Nat) (E : Env), 1 ≤ d →
    freeRejected fl pos k ty = true → EnvGood fl E (k + mb) →
    Rej pos E (shiftBy (mb + d) k ty) (shiftBy mb k ty)
  | Top, _, _, _, _, _, _, h, _ => by simp [freeRejected] at h
  | TVar i, pos, k, mb, d, E, hd, h, hE => by
    simp only [freeRejected, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨hk, hp⟩ := h
    simp only [shiftBy, hk, ite_true]
    intro f
    cases pos with
    | true =>
      exact subCheck_tvar_false (m := i + (mb + d)) (by omega) f (by simp [fvGe])
    | false =>
      simp only [Bool.false_eq_true, false_or] at hp
      obtain ⟨B, hB, hn⟩ := hE (i - k) hp
      rw [show i - k + (k + mb) = i + mb by omega] at hB
      simp only [cond]
      cases f with
      | zero => simp [subCheck]
      | succ f =>
        rw [subCheck.eq_3 _ _ _ _ (by simp)]
        simp only [Typ.TVar.injEq, show i + mb ≠ i + (mb + d) by omega, ite_false, hB]
        exact subCheck_nonVar_tvar hn f E _
  | Arr a b, pos, k, mb, d, E, hd, h, hE => by
    simp only [freeRejected, Bool.or_eq_true] at h
    simp only [shiftBy]
    rcases h with h | h
    · exact Rej.arrL (freeRejected_rej a (!pos) k mb d E hd h hE) _ _
    · exact Rej.arrR (freeRejected_rej b pos k mb d E hd h hE) _ _
  | All a b, pos, k, mb, d, E, hd, h, hE => by
    simp only [freeRejected, Bool.or_eq_true] at h
    simp only [shiftBy]
    rcases h with h | h
    · exact Rej.allL (freeRejected_rej a (!pos) k mb d E hd h hE) _ _
    · refine Rej.allR (fun T => freeRejected_rej b pos (k + 1) mb d (EBound E T) hd h ?_) _ _
      have := hE.ebound T
      rwa [show k + mb + 1 = k + 1 + mb by omega] at this

/-- An occurrence of `TVar n` in the annotation `A` where some free variable of `ty` is rejected
(`occRejected`) makes `tsubst A n` of the correct and the buggy version of `ty` fail. -/
theorem occRejected_rej (ty : Typ) : ∀ (A : Typ) (pos : Bool) (n mb d : Nat) (E : Env), 1 ≤ d →
    occRejected fl ty pos n A = true → EnvGood fl E mb →
    Rej pos E (tsubst A n (shiftBy (mb + d) 0 ty)) (tsubst A n (shiftBy mb 0 ty))
  | Top, _, _, _, _, _, _, h, _ => by simp [occRejected] at h
  | TVar i, pos, n, mb, d, E, hd, h, hE => by
    simp only [occRejected, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [tsubst, Nat.lt_irrefl, ite_false, ite_true]
    exact freeRejected_rej fl ty pos 0 mb d E hd h (by simpa using hE)
  | Arr a b, pos, n, mb, d, E, hd, h, hE => by
    simp only [occRejected, Bool.or_eq_true] at h
    simp only [tsubst]
    rcases h with h | h
    · exact Rej.arrL (occRejected_rej ty a (!pos) n mb d E hd h hE) _ _
    · exact Rej.arrR (occRejected_rej ty b pos n mb d E hd h hE) _ _
  | All a b, pos, n, mb, d, E, hd, h, hE => by
    simp only [occRejected, Bool.or_eq_true] at h
    simp only [tsubst, tshift_shiftBy, Nat.add_comm 1 n]
    rcases h with h | h
    · exact Rej.allL (occRejected_rej ty a (!pos) n mb d E hd h hE) _ _
    · refine Rej.allR (fun T => ?_) _ _
      have := occRejected_rej ty b pos (n + 1) (mb + 1) d (EBound E T) hd h (hE.ebound T)
      rwa [show mb + 1 + d = mb + d + 1 by omega] at this

end

/-! ## Polarity bookkeeping -/

theorem freeRejected_nil {pos : Bool} {k : Nat} {ty : Typ} (fl : List Bool)
    (h : freeRejected [] pos k ty = true) : freeRejected fl pos k ty = true := by
  induction ty generalizing pos k with
  | Top => simp [freeRejected] at h
  | TVar i => simp [freeRejected] at h ⊢; exact ⟨h.1, Or.inl h.2⟩
  | Arr a b iha ihb =>
    simp only [freeRejected, Bool.or_eq_true] at h ⊢
    exact h.imp iha ihb
  | All a b iha ihb =>
    simp only [freeRejected, Bool.or_eq_true] at h ⊢
    exact h.imp iha ihb

theorem occRejected_nil {ty : Typ} {pos : Bool} {n : Nat} {A : Typ} (fl : List Bool)
    (h : occRejected [] ty pos n A = true) : occRejected fl ty pos n A = true := by
  induction A generalizing pos n with
  | Top => simp [occRejected] at h
  | TVar i =>
    simp only [occRejected, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, freeRejected_nil fl h.2⟩
  | Arr a b iha ihb =>
    simp only [occRejected, Bool.or_eq_true] at h ⊢
    exact h.imp iha ihb
  | All a b iha ihb =>
    simp only [occRejected, Bool.or_eq_true] at h ⊢
    exact h.imp iha ihb

/-- A free variable occurs at one of the two polarities. -/
theorem typHasFree_polar {k : Nat} {ty : Typ} (h : typHasFree k ty = true) (pos : Bool) :
    freeRejected [] pos k ty = true ∨ freeRejected [] (!pos) k ty = true := by
  induction ty generalizing k pos with
  | Top => simp [typHasFree] at h
  | TVar i => cases pos <;> simp_all [typHasFree, freeRejected]
  | Arr a b iha ihb =>
    simp only [typHasFree, Bool.or_eq_true] at h
    simp only [freeRejected, Bool.or_eq_true, Bool.not_not]
    rcases h with h | h
    · rcases iha h (!pos) with h' | h'
      · exact Or.inl (Or.inl h')
      · rw [Bool.not_not] at h'; exact Or.inr (Or.inl h')
    · rcases ihb h pos with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr (Or.inr h')
  | All a b iha ihb =>
    simp only [typHasFree, Bool.or_eq_true] at h
    simp only [freeRejected, Bool.or_eq_true, Bool.not_not]
    rcases h with h | h
    · rcases iha h (!pos) with h' | h'
      · exact Or.inl (Or.inl h')
      · rw [Bool.not_not] at h'; exact Or.inr (Or.inl h')
    · rcases ihb h pos with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr (Or.inr h')

/-- An occurrence of `TVar n`, with `ty` having a free variable, is rejected at one of the two
polarities. -/
theorem typMentions_polar {ty : Typ} (hty : typHasFree 0 ty = true) {n : Nat} {A : Typ}
    (h : typMentions n A = true) (pos : Bool) :
    occRejected [] ty pos n A = true ∨ occRejected [] ty (!pos) n A = true := by
  induction A generalizing n pos with
  | Top => simp [typMentions] at h
  | TVar i =>
    simp only [typMentions, beq_iff_eq] at h
    subst h
    simp only [occRejected, beq_self_eq_true, Bool.true_and]
    exact typHasFree_polar hty pos
  | Arr a b iha ihb =>
    simp only [typMentions, Bool.or_eq_true] at h
    simp only [occRejected, Bool.or_eq_true, Bool.not_not]
    rcases h with h | h
    · rcases iha h (!pos) with h' | h'
      · exact Or.inl (Or.inl h')
      · rw [Bool.not_not] at h'; exact Or.inr (Or.inl h')
    · rcases ihb h pos with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr (Or.inr h')
  | All a b iha ihb =>
    simp only [typMentions, Bool.or_eq_true] at h
    simp only [occRejected, Bool.or_eq_true, Bool.not_not]
    rcases h with h | h
    · rcases iha h (!pos) with h' | h'
      · exact Or.inl (Or.inl h')
      · rw [Bool.not_not] at h'; exact Or.inr (Or.inl h')
    · rcases ihb h pos with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr (Or.inr h')

theorem beq_ne {a b : Nat} (h : a ≠ b) : (a == b) = false :=
  Bool.eq_false_iff.mpr (fun h' => h (by simpa using h'))

/-- Shifting an annotation above `c ≤ n` moves its occurrences of `TVar n` to `TVar (n + k)`. -/
theorem occRejected_shiftBy (fl : List Bool) (ty : Typ) (pos : Bool) {k c n : Nat} (h : c ≤ n)
    (A : Typ) : occRejected fl ty pos (n + k) (shiftBy k c A) = occRejected fl ty pos n A := by
  induction A generalizing pos c n with
  | Top => rfl
  | TVar i =>
    by_cases hi : c ≤ i
    · simp only [shiftBy, hi, ite_true, occRejected]
      by_cases hin : i = n
      · subst hin; simp
      · rw [beq_ne (show i + k ≠ n + k by omega), beq_ne hin]
    · simp only [shiftBy, hi, ite_false, occRejected]
      rw [beq_ne (show i ≠ n + k by omega), beq_ne (show i ≠ n by omega)]
  | Arr a b iha ihb => simp [shiftBy, occRejected, iha _ h, ihb _ h]
  | All a b iha ihb =>
    simp only [shiftBy, occRejected, iha _ h]
    rw [show n + k + 1 = n + 1 + k by omega, ihb _ (c := c + 1) (n := n + 1) (by omega)]

/-! ## Small facts about binders and bounds -/

/-- `T` is `All _ (TVar 0)`: a bound whose instantiation returns the type argument. -/
def isAll0 : Typ → Bool
  | All _ (TVar 0) => true
  | _ => false

theorem isAll0_some {T : Typ} (h : isAll0 T = true) : ∃ B1, T = All B1 (TVar 0) := by
  match T, h with
  | All B1 (TVar 0), _ => exact ⟨B1, rfl⟩

theorem isAll0_tshift {T : Typ} (c : Nat) (h : isAll0 T = true) : isAll0 (tshift c T) = true := by
  obtain ⟨B1, rfl⟩ := isAll0_some h
  simp [tshift, isAll0]

theorem isAll0_tsubst {T : Typ} (c : Nat) (U : Typ) (h : isAll0 T = true) :
    isAll0 (tsubst T c U) = true := by
  obtain ⟨B1, rfl⟩ := isAll0_some h
  simp [tsubst, isAll0, show 0 < 1 + c by omega]

/-- b's flag of a body binder: its bound stays a non-variable once `X` (`TVar n`) is replaced. -/
theorem nonVar_tsubst {a ty : Typ} {n m : Nat}
    (h : (nonVar a || (a == TVar n && nonVar ty)) = true) :
    nonVar (tsubst a n (shiftBy m 0 ty)) = true := by
  cases a with
  | TVar i =>
    rw [show nonVar (TVar i) = false from rfl] at h
    simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq, Typ.TVar.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [tsubst, Nat.lt_irrefl, ite_false, ite_true]
    rw [nonVar_shiftBy]; exact h
  | _ => rfl

theorem allBoundIs_some {n : Nat} {a : Typ} (h : allBoundIs n a = true) :
    ∃ r, a = All (TVar n) r := by
  match a, h with
  | All (TVar i) r, h => simp [allBoundIs] at h; exact ⟨r, by rw [h]⟩

/-- b's index of the binder named by `TVar m` (see `namedTBinder`). -/
def namedIdx (len m tlen : Nat) : Option Nat → Option Nat
  | none => some (m + (len - tlen))
  | some xi =>
    if m < xi then some (m + (len - tlen)) else if m = xi then none else some (m - 1 + (len - tlen))

theorem namedTBinder_eq (tbs : List TBinder) (m tlen : Nat) (xAt : Option Nat) :
    namedTBinder tbs m tlen xAt = (namedIdx tbs.length m tlen xAt).bind (fun j => tbs[j]?) := by
  cases xAt with
  | none => rfl
  | some xi =>
    by_cases h1 : m < xi <;> by_cases h2 : m = xi <;> simp [namedTBinder, namedIdx, h1, h2]

theorem namedIdx_succ {len m tlen : Nat} (h : tlen ≤ len) (xAt : Option Nat) :
    namedIdx (len + 1) m tlen xAt = (namedIdx len m tlen xAt).map (· + 1) := by
  cases xAt with
  | none => simp [namedIdx]; omega
  | some xi =>
    by_cases h1 : m < xi <;> by_cases h2 : m = xi <;> simp [namedIdx, h1, h2] <;> omega

/-- The index in the input's environment (which still has the redex binder `X` below the `n` body
binders) of the `j`-th spine type binder. -/
def inIdx (n j : Nat) : Nat := if j < n then j else j + 1

/-! ## Inversion of the checker -/

theorem getTyp_var_inv {f : Nat} {e : Env} {i : Nat} {T : Typ} (h : getTyp f e (Var i) = some T) :
    getVar e i = some T := by
  simp only [getTyp] at h
  split at h
  · exact h
  · simp at h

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

theorem getTyp_tapp_inv {f : Nat} {e : Env} {t1 : Term} {U ty : Typ}
    (h : getTyp f e (TApp t1 U) = some ty) :
    ∃ T1 T11 T12, getTyp f e t1 = some T1 ∧ promoteTVar f e T1 = some (All T11 T12) ∧
      subCheck f e U T11 = true ∧ ty = tsubst T12 0 U := by
  simp only [getTyp] at h
  split at h
  · rename_i T1 h1
    split at h
    · rename_i T11 T12 hp
      split at h
      · rename_i hs
        simp only [Option.some.injEq] at h
        exact ⟨T1, T11, T12, h1, hp, hs, h.symm⟩
      · simp at h
    · simp at h
  · simp at h

theorem promoteTVar_all {f : Nat} {e : Env} {A B R : Typ} (h : promoteTVar f e (All A B) = some R) :
    R = All A B := by
  cases f with
  | zero => simp [promoteTVar] at h
  | succ f =>
    rw [promoteTVar.eq_3 _ _ _ (by simp) (fun _ _ _ h => by cases h)] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h; exact h.symm

/-- A type application of a variable whose type is a type variable bounded by `All B1 B2`. -/
theorem getTyp_tapp_tvar {fu : Nat} {e : Env} {fv j : Nat} {arg B1 B2 R : Typ}
    (hv : getVar e fv = some (TVar j)) (hb : getBound e j = some (All B1 B2))
    (h : getTyp fu e (TApp (Var fv) arg) = some R) :
    subCheck fu e arg B1 = true ∧ R = tsubst B2 0 arg := by
  obtain ⟨T1, T11, T12, h1, hp, hs, rfl⟩ := getTyp_tapp_inv h
  rw [getTyp_var_inv h1] at hv
  cases hv
  cases fu with
  | zero => simp [promoteTVar] at hp
  | succ fu =>
    simp only [promoteTVar, hb] at hp
    have := promoteTVar_all hp
    simp only [Typ.All.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨hs, rfl⟩

/-! ## The step on spines -/

theorem fromMaybe_pstep_abs (a : Typ) (b : Term) :
    fromMaybe (Abs a b) (pstep (Abs a b)) = Abs a (fromMaybe b (pstep b)) := by
  cases hb : pstep b <;> simp [pstep, hb, fromMaybe]

theorem fromMaybe_pstep_tabs (a : Typ) (b : Term) :
    fromMaybe (TAbs a b) (pstep (TAbs a b)) = TAbs a (fromMaybe b (pstep b)) := by
  cases hb : pstep b <;> simp [pstep, hb, fromMaybe]

theorem pstep_tapp_var (fv : Nat) (arg : Typ) : pstep (TApp (Var fv) arg) = none := by
  simp [pstep]

/-! ## The body spine -/

section
variable (ty : Typ)

/-- How b's lists for the body spine (`tbs` / `vbs`, at `TAbs` depth `n`) describe the three
environments: `Ein` types the input (it has the redex binder `X` below the body binders), `Er`
types the reduct (the outer binders and the buggily substituted body binders), and `Es` is the
environment of the final `subCheck` (the input type's, i.e. correctly substituted, bounds). -/
structure BodyInv (tbs : List TBinder) (vbs : List VBinder) (deep : Bool) (n : Nat)
    (Ein Er Es : Env) : Prop where
  deep_n : deep = decide (1 ≤ n)
  es : EnvGood (tbs.map (·.2.1)) Es 0
  er : EnvGood (tbs.map (·.2.1)) Er 0
  tbsR : ∀ j A hl xb, tbs[j]? = some (A, hl, xb) → ∃ B, getBound Er j = some B ∧
    (isAll0 A = true → isAll0 B = true) ∧ (xb = true → ∃ B2, B = All (shiftBy n 0 ty) B2)
  tbsIn : ∀ j A hl xb, tbs[j]? = some (A, hl, xb) → isAll0 A = true →
    ∃ B, getBound Ein (inIdx n j) = some B ∧ isAll0 B = true
  vbsR : ∀ f a h tlen xAt, vbs[f]? = some (a, h, tlen, xAt) → tlen ≤ tbs.length ∧
    ∀ m j, a = TVar m → namedIdx tbs.length m tlen xAt = some j → getVar Er f = some (TVar j)
  vbsIn : ∀ f m h tlen xAt j, vbs[f]? = some (TVar m, h, tlen, xAt) →
    namedIdx tbs.length m tlen xAt = some j → getVar Ein f = some (TVar (inIdx n j))
  vbsHit : ∀ f a tlen xAt, vbs[f]? = some (a, true, tlen, xAt) → ∃ n0, 1 ≤ n0 ∧ n0 ≤ n ∧
    occRejected [] ty false n0 a = true ∧ getVar Ein f = some (shiftBy (n - n0) 0 a) ∧
    getVar Er f = some (shiftBy (n - n0) 0 (tsubst a n0 ty))

variable {ty}

/-- Pushing a body `Abs a` whose annotation is not rejected outright. -/
theorem BodyInv.abs {tbs : List TBinder} {vbs : List VBinder} {deep : Bool} {n : Nat}
    {Ein Er Es : Env} (I : BodyInv ty tbs vbs deep n Ein Er Es) (a : Typ)
    (h1 : (deep && occRejected (tbs.map (·.2.1)) ty true n a) = false) :
    BodyInv ty tbs ((a, deep && typMentions n a && typHasFree 0 ty, tbs.length, some n) :: vbs)
      deep n (EVar Ein a) (EVar Er (tsubst a n ty)) Es where
  deep_n := I.deep_n
  es := I.es
  er := I.er.evar _
  tbsR := fun j A hl xb h => by simpa using I.tbsR j A hl xb h
  tbsIn := fun j A hl xb h hA => by simpa using I.tbsIn j A hl xb h hA
  vbsR := by
    intro f a' h tlen xAt hf
    cases f with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, -, rfl, rfl⟩ := hf
      refine ⟨Nat.le_refl _, fun m j ha hj => ?_⟩
      subst ha
      simp only [getVar_evar_zero, Option.some.injEq]
      by_cases hm1 : m < n
      · simp [namedIdx, hm1] at hj; subst hj; simp [tsubst, hm1]
      · by_cases hm2 : m = n
        · simp [namedIdx, hm2] at hj
        · simp [namedIdx, hm1, hm2] at hj; subst hj; simp [tsubst, hm1, hm2]
    | succ f =>
      simp only [List.getElem?_cons_succ] at hf
      obtain ⟨hl, hv⟩ := I.vbsR f a' h tlen xAt hf
      exact ⟨hl, fun m j ha hj => by simpa using hv m j ha hj⟩
  vbsIn := by
    intro f m h tlen xAt j hf hj
    cases f with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, -, rfl, rfl⟩ := hf
      simp only [getVar_evar_zero, Option.some.injEq, Typ.TVar.injEq]
      by_cases hm1 : m < n
      · simp [namedIdx, hm1] at hj; subst hj; simp [inIdx, hm1]
      · by_cases hm2 : m = n
        · simp [namedIdx, hm2] at hj
        · simp [namedIdx, hm1, hm2] at hj; subst hj; rw [inIdx, ite_eq_right (by omega)]; omega
    | succ f =>
      simp only [List.getElem?_cons_succ] at hf
      simpa using I.vbsIn f m h tlen xAt j hf hj
  vbsHit := by
    intro f a' tlen xAt hf
    cases f with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, hhit, -, -⟩ := hf
      simp only [Bool.and_eq_true] at hhit
      obtain ⟨⟨hdeep, hment⟩, hfree⟩ := hhit
      have hn : 1 ≤ n := by have := I.deep_n; simp_all
      have hnot : occRejected [] ty true n a = false := by
        cases hc : occRejected [] ty true n a with
        | false => rfl
        | true => rw [hdeep, occRejected_nil _ hc] at h1; simp at h1
      have hpol := typMentions_polar hfree hment true
      rw [hnot] at hpol
      refine ⟨n, hn, Nat.le_refl _, by simpa using hpol, ?_, ?_⟩ <;> simp [shiftBy_zero]
    | succ f =>
      simp only [List.getElem?_cons_succ] at hf
      simpa using I.vbsHit f a' tlen xAt hf

/-- Pushing a body `TAbs a`. -/
theorem BodyInv.tabs {tbs : List TBinder} {vbs : List VBinder} {deep : Bool} {n : Nat}
    {Ein Er Es : Env} (I : BodyInv ty tbs vbs deep n Ein Er Es) (a : Typ) :
    BodyInv ty ((a, nonVar a || (a == TVar n && nonVar ty), !deep && allBoundIs n a) :: tbs) vbs
      true (n + 1) (EBound Ein a) (EBound Er (tsubst a n ty))
      (EBound Es (tsubst a n (shiftBy n 0 ty))) where
  deep_n := by simp
  es := by
    rw [List.map_cons]
    exact I.es.push (fun h => nonVar_tsubst h)
  er := by
    rw [List.map_cons]
    refine I.er.push (fun h => ?_)
    have := nonVar_tsubst (m := 0) h
    rwa [shiftBy_zero] at this
  tbsR := by
    intro j A hl xb hj
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, -, rfl⟩ := hj
      refine ⟨tshift 0 (tsubst a n ty), by simp, fun hA => isAll0_tshift 0 (isAll0_tsubst n ty hA),
        fun hx => ?_⟩
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hx
      obtain ⟨hdeep, hall⟩ := hx
      have hn : n = 0 := by have := I.deep_n; simp_all
      subst hn
      obtain ⟨r, rfl⟩ := allBoundIs_some hall
      refine ⟨tshift 1 (tsubst r 1 (tshift 0 ty)), ?_⟩
      simp [tsubst, tshift, ← tshift_shiftBy, shiftBy_zero]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      obtain ⟨B, hB, hA, hx⟩ := I.tbsR j A hl xb hj
      refine ⟨tshift 0 B, by simp [hB], fun h => isAll0_tshift 0 (hA h), fun h => ?_⟩
      obtain ⟨B2, rfl⟩ := hx h
      exact ⟨tshift 1 B2, by simp [tshift, tshift_shiftBy]⟩
  tbsIn := by
    intro j A hl xb hj hA
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, -, -⟩ := hj
      exact ⟨tshift 0 a, by simp [inIdx], isAll0_tshift 0 hA⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      obtain ⟨B, hB, hB0⟩ := I.tbsIn j A hl xb hj hA
      refine ⟨tshift 0 B, ?_, isAll0_tshift 0 hB0⟩
      have : inIdx (n + 1) (j + 1) = inIdx n j + 1 := by
        simp only [inIdx]; by_cases h : j < n <;> simp [h]
      rw [this, getBound_ebound_succ, hB]; rfl
  vbsR := by
    intro f a h tlen xAt hf
    obtain ⟨hl, hv⟩ := I.vbsR f a h tlen xAt hf
    refine ⟨by simp; omega, fun m j ha hj => ?_⟩
    rw [List.length_cons, namedIdx_succ hl] at hj
    obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp hj
    simp [hv m j' ha hj', tshift]; omega
  vbsIn := by
    intro f m h tlen xAt j hf hj
    obtain ⟨hl, -⟩ := I.vbsR f (TVar m) h tlen xAt hf
    rw [List.length_cons, namedIdx_succ hl] at hj
    obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp hj
    simp only [getVar_ebound, I.vbsIn f m h tlen xAt j' hf hj', Option.map_some, tshift,
      Nat.zero_le, ite_true, Option.some.injEq, Typ.TVar.injEq]
    simp only [inIdx]; by_cases h : j' < n <;> simp [h] <;> omega
  vbsHit := by
    intro f a tlen xAt hf
    obtain ⟨n0, h1, h2, hocc, hin, hr⟩ := I.vbsHit f a tlen xAt hf
    refine ⟨n0, h1, by omega, hocc, ?_, ?_⟩
    · simp [hin, tshift_shiftBy, show n + 1 - n0 = n - n0 + 1 by omega]
    · simp [hr, tshift_shiftBy, show n + 1 - n0 = n - n0 + 1 by omega]

/-- **The body spine.** If b's `bodyHit` holds, the reduct's type (if any) is rejected against the
input's type, at every fuel. -/
theorem body_rej (fi fr : Nat) : ∀ (s : Term) (tbs : List TBinder) (vbs : List VBinder) (deep : Bool)
    (n : Nat) (Ein Er Es : Env) (Tin R : Typ), BodyInv ty tbs vbs deep n Ein Er Es →
    bodyHit ty tbs vbs deep n s = true → getTyp fi Ein s = some Tin →
    getTyp fr Er (substTyp (fromMaybe s (pstep s)) n ty) = some R →
    ∀ f, subCheck f Es R (tsubst Tin n (shiftBy n 0 ty)) = false
  | Var i, tbs, vbs, deep, n, Ein, Er, Es, Tin, R, I, hb, hin, hr => by
    simp only [bodyHit] at hb
    split at hb
    · rename_i a hit tlen xAt hv
      subst hb
      obtain ⟨n0, h1, h2, hocc, hvin, hvr⟩ := I.vbsHit i a tlen xAt hv
      rw [getTyp_var_inv hin, Option.some.injEq] at hvin
      subst hvin
      have hp : pstep (Var i) = none := rfl
      rw [hp] at hr
      have hr' := getTyp_var_inv hr
      rw [hvr, Option.some.injEq] at hr'
      subst hr'
      obtain ⟨k, rfl⟩ : ∃ k, n = n0 + k := ⟨n - n0, by omega⟩
      rw [Nat.add_sub_cancel_left, shiftBy_tsubst (Nat.zero_le n0)]
      have hocc' : occRejected [] ty false (n0 + k) (shiftBy k 0 a) = true := by
        rw [occRejected_shiftBy [] ty false (Nat.zero_le n0)]; exact hocc
      have := occRejected_rej [] ty (shiftBy k 0 a) false (n0 + k) k n0 Es h1 hocc'
        (EnvGood.nil Es k)
      intro f
      have hf := this f
      simp only [cond] at hf
      rwa [show k + n0 = n0 + k by omega] at hf
    · simp at hb
  | Abs a b, tbs, vbs, deep, n, Ein, Er, Es, Tin, R, I, hb, hin, hr => by
    obtain ⟨Tb, hTb, rfl⟩ := getTyp_abs_inv hin
    rw [fromMaybe_pstep_abs] at hr
    obtain ⟨Rb, hRb, rfl⟩ := getTyp_abs_inv (show getTyp fr Er (Abs (tsubst a n ty)
      (substTyp (fromMaybe b (pstep b)) n ty)) = some R from hr)
    simp only [bodyHit, Bool.or_eq_true] at hb
    intro f
    cases f with
    | zero => simp [subCheck]
    | succ f =>
      simp only [tsubst]
      rw [subCheck.eq_4]
      by_cases h1 : (deep && occRejected (tbs.map (·.2.1)) ty true n a) = true
      · simp only [Bool.and_eq_true] at h1
        have hn : 1 ≤ n := by have := I.deep_n; simp_all
        have := occRejected_rej _ ty a true n 0 n Es hn h1.2 I.es f
        simp only [cond, Nat.zero_add, shiftBy_zero] at this
        rw [this, Bool.false_and]
      · have h1' : (deep && occRejected (tbs.map (·.2.1)) ty true n a) = false := by
          simpa using h1
        have hb' := hb.resolve_left h1
        rw [body_rej fi fr b tbs _ deep n _ _ Es Tb Rb (I.abs a h1') hb' hTb hRb f, Bool.and_false]
  | TAbs a b, tbs, vbs, deep, n, Ein, Er, Es, Tin, R, I, hb, hin, hr => by
    obtain ⟨Tb, hTb, rfl⟩ := getTyp_tabs_inv hin
    rw [fromMaybe_pstep_tabs] at hr
    obtain ⟨Rb, hRb, rfl⟩ := getTyp_tabs_inv (show getTyp fr Er (TAbs (tsubst a n ty)
      (substTyp (fromMaybe b (pstep b)) (1 + n) ty)) = some R from hr)
    rw [Nat.add_comm 1 n] at hRb
    simp only [bodyHit, Bool.or_eq_true] at hb
    intro f
    cases f with
    | zero => simp [subCheck]
    | succ f =>
      simp only [tsubst, tshift_shiftBy, Nat.add_comm 1 n]
      rw [subCheck.eq_5]
      by_cases h1 : (deep && occRejected (tbs.map (·.2.1)) ty true n a) = true
      · simp only [Bool.and_eq_true] at h1
        have hn : 1 ≤ n := by have := I.deep_n; simp_all
        have := occRejected_rej _ ty a true n 0 n Es hn h1.2 I.es f
        simp only [cond, Nat.zero_add, shiftBy_zero] at this
        rw [this, Bool.false_and]
      · have hb' := hb.resolve_left h1
        rw [body_rej fi fr b _ vbs true (n + 1) _ _ _ Tb Rb (I.tabs a) hb' hTb hRb f,
          Bool.and_false]
  | App _ _, _, _, _, _, _, _, _, _, _, _, hb, _, _ => by simp [bodyHit] at hb
  | TApp (Var fv) arg, tbs, vbs, deep, n, Ein, Er, Es, Tin, R, I, hb, hin, hr => by
    simp only [bodyHit, Bool.and_eq_true] at hb
    obtain ⟨hdeep, hb⟩ := hb
    have hn : 1 ≤ n := by have := I.deep_n; simp_all
    rw [pstep_tapp_var] at hr
    change getTyp fr Er (TApp (Var fv) (tsubst arg n ty)) = some R at hr
    rcases hvb : vbs[fv]? with _ | ⟨a, h, tlen, xAt⟩
    · simp [leafTAppRejected, hvb] at hb
    cases a with
    | TVar m =>
      rcases hnb : namedTBinder tbs m tlen xAt with _ | ⟨A, hl, xb⟩
      · simp [leafTAppRejected, hvb, hnb] at hb
      cases A with
      | All bnd res =>
        simp only [leafTAppRejected, hvb, hnb] at hb
        rw [namedTBinder_eq] at hnb
        obtain ⟨j, hj, htj⟩ := Option.bind_eq_some_iff.mp hnb
        have hvr := (I.vbsR fv (TVar m) h tlen xAt hvb).2 m j rfl hj
        obtain ⟨B, hB, hB0, hBx⟩ := I.tbsR j _ hl xb htj
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
        rcases hb with ⟨rfl, hocc⟩ | ⟨⟨hxb, rfl⟩, hfree⟩
        · -- (3a) the result type is the argument, compared covariantly
          obtain ⟨B1, rfl⟩ := isAll0_some (hB0 rfl)
          obtain ⟨-, rfl⟩ := getTyp_tapp_tvar hvr hB hr
          obtain ⟨B', hB', hB'0⟩ := I.tbsIn j _ hl xb htj rfl
          obtain ⟨B1', rfl⟩ := isAll0_some hB'0
          obtain ⟨-, hTin⟩ := getTyp_tapp_tvar (I.vbsIn fv m h tlen xAt j hvb hj) hB' hin
          rw [hTin]
          have := occRejected_rej _ ty arg false n 0 n Es hn hocc I.es
          intro f
          have hf := this f
          simp only [cond, Nat.zero_add, shiftBy_zero] at hf
          simpa [tsubst] using hf
        · -- (3b) the argument check `ty <: shiftBy n 0 ty` fails in the reduct
          obtain ⟨B2, rfl⟩ := hBx hxb
          obtain ⟨hs, -⟩ := getTyp_tapp_tvar hvr hB hr
          have := freeRejected_rej _ ty false 0 0 n Er hn hfree I.er fr
          simp only [cond, Nat.zero_add, shiftBy_zero] at this
          simp [tsubst, this] at hs
      | _ => simp [leafTAppRejected, hvb, hnb] at hb
    | _ => simp [leafTAppRejected, hvb] at hb
  | TApp (Abs _ _) _, _, _, _, _, _, _, _, _, _, _, hb, _, _ => by simp [bodyHit] at hb
  | TApp (App _ _) _, _, _, _, _, _, _, _, _, _, _, hb, _, _ => by simp [bodyHit] at hb
  | TApp (TAbs _ _) _, _, _, _, _, _, _, _, _, _, _, hb, _, _ => by simp [bodyHit] at hb
  | TApp (TApp _ _) _, _, _, _, _, _, _, _, _, _, _, hb, _, _ => by simp [bodyHit] at hb

end

/-! ## The outer spine -/

/-- How b's lists for the outer spine describe the input's environment `Ein` (which is also the
reduct's there) and the `subCheck` environment `Es`. -/
structure OuterInv (tbs : List TBinder) (vbs : List VBinder) (Ein Es : Env) : Prop where
  es : EnvGood (tbs.map (·.2.1)) Es 0
  ein : EnvGood (tbs.map (·.2.1)) Ein 0
  tbsO : ∀ j A hl xb, tbs[j]? = some (A, hl, xb) → xb = false ∧
    ∃ B, getBound Ein j = some B ∧ (isAll0 A = true → isAll0 B = true)
  vbsO : ∀ f a h tlen xAt, vbs[f]? = some (a, h, tlen, xAt) → h = false ∧ xAt = none ∧
    tlen ≤ tbs.length ∧ ∀ m, a = TVar m → getVar Ein f = some (TVar (m + (tbs.length - tlen)))

theorem OuterInv.init : OuterInv [] [] .Empty .Empty where
  es := EnvGood.nil _ _
  ein := EnvGood.nil _ _
  tbsO := fun _ _ _ _ h => by simp at h
  vbsO := fun _ _ _ _ _ h => by simp at h

theorem OuterInv.abs {tbs : List TBinder} {vbs : List VBinder} {Ein Es : Env}
    (I : OuterInv tbs vbs Ein Es) (a : Typ) :
    OuterInv tbs ((a, false, tbs.length, none) :: vbs) (EVar Ein a) Es where
  es := I.es
  ein := I.ein.evar a
  tbsO := fun j A hl xb h => by simpa using I.tbsO j A hl xb h
  vbsO := by
    intro f a' h tlen xAt hf
    cases f with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
      exact ⟨rfl, rfl, Nat.le_refl _, fun m hm => by simp [hm]⟩
    | succ f =>
      simp only [List.getElem?_cons_succ] at hf
      simpa using I.vbsO f a' h tlen xAt hf

theorem OuterInv.tabs {tbs : List TBinder} {vbs : List VBinder} {Ein Es : Env}
    (I : OuterInv tbs vbs Ein Es) (a : Typ) :
    OuterInv ((a, nonVar a, false) :: tbs) vbs (EBound Ein a) (EBound Es a) where
  es := by rw [List.map_cons]; exact I.es.push id
  ein := by rw [List.map_cons]; exact I.ein.push id
  tbsO := by
    intro j A hl xb hj
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, -, rfl⟩ := hj
      exact ⟨rfl, tshift 0 a, by simp, isAll0_tshift 0⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      obtain ⟨hx, B, hB, hA⟩ := I.tbsO j A hl xb hj
      exact ⟨hx, tshift 0 B, by simp [hB], fun h => isAll0_tshift 0 (hA h)⟩
  vbsO := by
    intro f a' h tlen xAt hf
    obtain ⟨hh, hx, hl, hv⟩ := I.vbsO f a' h tlen xAt hf
    refine ⟨hh, hx, by simp; omega, fun m hm => ?_⟩
    simp [hv m hm, tshift]; omega

/-- Entering the redex body: `Ein` gets the redex binder `X`, the reduct keeps the outer
environment. -/
theorem OuterInv.body {ty : Typ} {tbs : List TBinder} {vbs : List VBinder} {Ein Es : Env}
    (I : OuterInv tbs vbs Ein Es) (B : Typ) : BodyInv ty tbs vbs false 0 (EBound Ein B) Ein Es where
  deep_n := rfl
  es := I.es
  er := I.ein
  tbsR := by
    intro j A hl xb hj
    obtain ⟨hx, B', hB', hA⟩ := I.tbsO j A hl xb hj
    exact ⟨B', hB', hA, fun h => by simp [hx] at h⟩
  tbsIn := by
    intro j A hl xb hj hA
    obtain ⟨-, B', hB', hA'⟩ := I.tbsO j A hl xb hj
    exact ⟨tshift 0 B', by simp [inIdx, hB'], isAll0_tshift 0 (hA' hA)⟩
  vbsR := by
    intro f a h tlen xAt hf
    obtain ⟨-, rfl, hl, hv⟩ := I.vbsO f a h tlen xAt hf
    exact ⟨hl, fun m j hm hj => by simp only [namedIdx, Option.some.injEq] at hj; rw [← hj]; exact hv m hm⟩
  vbsIn := by
    intro f m h tlen xAt j hf hj
    obtain ⟨-, rfl, -, hv⟩ := I.vbsO f _ h tlen xAt hf
    simp only [namedIdx, Option.some.injEq] at hj
    subst hj
    simp [hv m rfl, inIdx, tshift]; omega
  vbsHit := by
    intro f a tlen xAt hf
    obtain ⟨h, -⟩ := I.vbsO f a true tlen xAt hf
    simp at h

/-- **The outer spine.** If b's `spineHit` holds, the input steps, and the reduct's type (if any)
is rejected against the input's type, at every fuel. -/
theorem outer_rej (fi fr : Nat) : ∀ (t : Term) (tbs : List TBinder) (vbs : List VBinder)
    (Ein Es : Env) (T : Typ), OuterInv tbs vbs Ein Es → spineHit tbs vbs t = true →
    getTyp fi Ein t = some T →
    ∃ t', pstep t = some t' ∧ ∀ R, getTyp fr Ein t' = some R → ∀ f, subCheck f Es R T = false
  | Abs a b, tbs, vbs, Ein, Es, T, I, hs, ht => by
    obtain ⟨Tb, hTb, rfl⟩ := getTyp_abs_inv ht
    obtain ⟨b', hb', hrej⟩ := outer_rej fi fr b tbs _ (EVar Ein a) Es Tb (I.abs a)
      (by simpa [spineHit] using hs) hTb
    refine ⟨Abs a b', by simp [pstep, hb'], fun R hR f => ?_⟩
    obtain ⟨Rb, hRb, rfl⟩ := getTyp_abs_inv hR
    cases f with
    | zero => simp [subCheck]
    | succ f => rw [subCheck.eq_4, hrej Rb hRb f, Bool.and_false]
  | TAbs a b, tbs, vbs, Ein, Es, T, I, hs, ht => by
    obtain ⟨Tb, hTb, rfl⟩ := getTyp_tabs_inv ht
    obtain ⟨b', hb', hrej⟩ := outer_rej fi fr b _ vbs (EBound Ein a) (EBound Es a) Tb (I.tabs a)
      (by simpa [spineHit] using hs) hTb
    refine ⟨TAbs a b', by simp [pstep, hb'], fun R hR f => ?_⟩
    obtain ⟨Rb, hRb, rfl⟩ := getTyp_tabs_inv hR
    cases f with
    | zero => simp [subCheck]
    | succ f => rw [subCheck.eq_5, hrej Rb hRb f, Bool.and_false]
  | TApp (TAbs B body) ty, tbs, vbs, Ein, Es, T, I, hs, ht => by
    obtain ⟨T1, T11, T12, h1, hp, -, rfl⟩ := getTyp_tapp_inv ht
    obtain ⟨Tb, hTb, rfl⟩ := getTyp_tabs_inv h1
    have h12 : T12 = Tb := by
      have := promoteTVar_all hp
      simp only [Typ.All.injEq] at this
      exact this.2
    subst h12
    refine ⟨substTyp (fromMaybe body (pstep body)) 0 ty, by simp [pstep], fun R hR f => ?_⟩
    have := body_rej (ty := ty) fi fr body tbs vbs false 0 (EBound Ein B) Ein Es T12 R (I.body B)
      (by simpa [spineHit] using hs) hTb hR f
    rwa [shiftBy_zero] at this
  | Var _, _, _, _, _, _, _, hs, _ => by simp [spineHit] at hs
  | App _ _, _, _, _, _, _, _, hs, _ => by simp [spineHit] at hs
  | TApp (Var _) _, _, _, _, _, _, _, hs, _ => by simp [spineHit] at hs
  | TApp (Abs _ _) _, _, _, _, _, _, _, hs, _ => by simp [spineHit] at hs
  | TApp (App _ _) _, _, _, _, _, _, _, hs, _ => by simp [spineHit] at hs
  | TApp (TApp _ _) _, _, _, _, _, _, _, hs, _ => by simp [spineHit] at hs

/-! ## Bug soundness -/

/-- **BS**: every valid member of b fails `SinglePreserve` on the buggy code. The reduct's check
fails at every fuel, not only at 1000. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  unfold Valid at hv
  unfold member at hm
  obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hv
  obtain ⟨t', hst, hrej⟩ := outer_rej 40 1000 x.t [] [] .Empty .Empty ty OuterInv.init hm hty
  unfold P Etna.Holds
  intro hP
  apply hP
  unfold SpecSb_subst_typ_tabs_no_shift.prop_SinglePreserve
  rw [hty]
  dsimp only
  rw [hst]
  simp only [mtypeCheck, typeCheck]
  cases hr : getTyp 1000 .Empty t' with
  | none => rfl
  | some ty' =>
    dsimp only
    rw [hrej ty' hr 1000]

end SystemF.Claims.subst_typ_tabs_no_shift.BS
