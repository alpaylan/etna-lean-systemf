import EtnaLean.SystemF.Claims.subst_typ_tabs_no_incr.Pred
import EtnaLean.SystemF.Claims.subst_typ_tabs_no_incr.Bridge
import EtnaLean.SystemF.Lib.Typ
/-!
# SystemF/subst_typ_tabs_no_incr: bug soundness (`member x → ¬ P x`)

Everything here is about the buggy code `SystemF.Sb_subst_typ_tabs_no_incr` (its `pstep` and its
type checker). The only outside facts used are the `tshift`/`tsubst` commutation law
`Lib.tshift_tsubst_le` (through `Bridge.tshift_eq` / `Bridge.tsubst_eq`).

The argument (the blind author's, made precise):

* **The two substitutions.** A member is `prefix[TApp (TAbs B body) a]`. The input's type at the
  redex is `tsubst Tb 0 a`, which at a spine position under `d` type binders substitutes at cutoff
  `d` with `A = shiftN d a`; the buggy `substTyp` keeps the cutoff at `0` and substitutes the same
  `A`. So an annotation `s` of the spine is `tsubst s d A` in the input's type and `tsubst s 0 A`
  in the reduct (and `shiftN m` of these for a variable used `m` type binders further in, which is
  `tsubst (shiftN m s) (m + d) A` against `tsubst (shiftN m s) m A`, `shiftN_tsubst`).
* **Leaves that surely fail** (`hit_false`). `hitG` (= `hitTyp` with an offset `m`) finds a
  variable where these two differ as `TVar n` / `A` against `TVar (n-1)` (argument polarity) or
  `A` against `TVar n` (result polarity). Every free variable of `A` is `≥ m + d + k`, and
  `getBound e y` has free variables `≥ y + 1`, so `subCheck f e L (TVar n)` is false whenever `L`'s
  free variables are all `> n` (`subCheck_tvar_false`), at every fuel. `subCheck` descends the
  shared structure as a conjunction (`AF_*`), so the whole comparison is false.
* **Eliminations** (`tail_false`). A variable of the spine eliminated by applications: its type is
  read off its annotation through the codomains (`follow`, `getTyp_chain`) on both sides. If the
  eliminated type is the substituted variable, the reduct sees `A = shiftN d a`, which promotes to
  `none` or to `shiftN d` of `a`'s promotion (`promote_shiftN`), so a `Top`/`∀` (`Top`/`→`) is not
  applied (type-applied), and a `_ → Top` (`∀_. Top`) gives `Top`.
* **The spine and the prefix** (`spine_false`, `prefix_false`): binders add the same `Arr`/`All`
  head on both sides. The failure holds at every fuel; if the reduct has no type, `typeCheck` is
  false anyway.
-/

namespace SystemF.Claims.subst_typ_tabs_no_incr.BS
open SystemF Typ Term Env SystemF.Sb_subst_typ_tabs_no_incr SystemF.SpecLibSb_subst_typ_tabs_no_incr

/-! ## Iterated shifts -/

/-- `tshift 0` applied `k` times. -/
def shiftN : Nat → Typ → Typ
  | 0, T => T
  | k + 1, T => tshift 0 (shiftN k T)

theorem shiftN_add (m n : Nat) (T : Typ) : shiftN m (shiftN n T) = shiftN (m + n) T := by
  induction m with
  | zero => simp [shiftN]
  | succ m ih => rw [show m + 1 + n = (m + n) + 1 by omega]; simp only [shiftN, ih]

theorem shiftN_tvar (m n : Nat) : shiftN m (TVar n) = TVar (n + m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [shiftN, ih, tshift, Nat.zero_le, ite_true]
    congr 1; omega

theorem shiftN_top (m : Nat) : shiftN m Top = Top := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [shiftN, ih, tshift]

theorem shiftN_arr (m : Nat) (p q : Typ) : shiftN m (Arr p q) = Arr (shiftN m p) (shiftN m q) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [shiftN, ih, tshift]

theorem shiftN_all (m : Nat) (p q : Typ) : ∃ p' q', shiftN m (All p q) = All p' q' := by
  induction m with
  | zero => exact ⟨p, q, rfl⟩
  | succ m ih =>
    obtain ⟨p', q', h⟩ := ih
    exact ⟨tshift 0 p', tshift (1 + 0) q', by simp only [shiftN, h, tshift]⟩

theorem shiftN_all_top (m : Nat) (p : Typ) : ∃ p', shiftN m (All p Top) = All p' Top := by
  induction m with
  | zero => exact ⟨p, rfl⟩
  | succ m ih =>
    obtain ⟨p', h⟩ := ih
    exact ⟨tshift 0 p', by simp only [shiftN, h, tshift]⟩

theorem shiftN_ne_tvar {T : Typ} (hT : ∀ n, T ≠ TVar n) (m : Nat) : ∀ n, shiftN m T ≠ TVar n := by
  induction m with
  | zero => exact hT
  | succ m ih =>
    intro n h
    simp only [shiftN] at h
    cases hX : shiftN m T with
    | TVar y => exact ih y hX
    | Top => rw [hX] at h; simp [tshift] at h
    | Arr _ _ => rw [hX] at h; simp [tshift] at h
    | All _ _ => rw [hX] at h; simp [tshift] at h

theorem tshift_tsubst0 (T P : Typ) (k : Nat) :
    tshift 0 (tsubst T k P) = tsubst (tshift 0 T) (k + 1) (tshift 0 P) := by
  rw [Bridge.tshift_eq, Bridge.tsubst_eq]
  exact Lib.tshift_tsubst_le T P (Nat.zero_le k)

theorem shiftN_tsubst (m : Nat) (q A : Typ) (c : Nat) :
    shiftN m (tsubst q c A) = tsubst (shiftN m q) (c + m) (shiftN m A) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [shiftN, ih, tshift_tsubst0, Nat.add_assoc]

theorem tsubst_all' (p q : Typ) (c : Nat) (A : Typ) :
    tsubst (All p q) c A = All (tsubst p c A) (tsubst q (c + 1) (tshift 0 A)) := by
  simp only [tsubst, Nat.add_comm]

/-! ## Free type variables bounded from below -/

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

theorem fvGe_shiftN (k : Nat) (T : Typ) : fvGe k 0 (shiftN k T) = true := by
  induction k with
  | zero => exact fvGe_zero 0 T
  | succ k ih => exact fvGe_tshift ih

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

/-! ## Comparisons that fail at every fuel -/

/-- `X <: Y` fails at every fuel and in every environment. -/
def AF (X Y : Typ) : Prop := ∀ f e, subCheck f e X Y = false

theorem AF_arr_dom {p1 q1 p2 q2 : Typ} (h : AF p2 p1) : AF (Arr p1 q1) (Arr p2 q2) := by
  intro f e
  cases f with
  | zero => simp [subCheck]
  | succ f => rw [subCheck.eq_4, h f e, Bool.false_and]

theorem AF_arr_cod {p1 q1 p2 q2 : Typ} (h : AF q1 q2) : AF (Arr p1 q1) (Arr p2 q2) := by
  intro f e
  cases f with
  | zero => simp [subCheck]
  | succ f => rw [subCheck.eq_4, h f e, Bool.and_false]

theorem AF_all_dom {p1 q1 p2 q2 : Typ} (h : AF p2 p1) : AF (All p1 q1) (All p2 q2) := by
  intro f e
  cases f with
  | zero => simp [subCheck]
  | succ f => rw [subCheck.eq_5, h f e, Bool.false_and]

theorem AF_all_cod {p1 q1 p2 q2 : Typ} (h : AF q1 q2) : AF (All p1 q1) (All p2 q2) := by
  intro f e
  cases f with
  | zero => simp [subCheck]
  | succ f => rw [subCheck.eq_5, h f (EBound e p2), Bool.and_false]

theorem AF_top {Y : Typ} (hY : Y ≠ Top) : AF Top Y := by
  intro f e
  cases f with
  | zero => simp [subCheck]
  | succ f => cases Y <;> first | rfl | exact absurd rfl hY

theorem AF_tvar {L : Typ} {n : Nat} (h : fvGe (n + 1) 0 L = true) : AF L (TVar n) :=
  fun f _ => subCheck_tvar_false (Nat.lt_succ_self n) f h

/-- Polarity: `true` asks for "intended `F` <: actual `B`", `false` for "actual `B` <: intended
`F`". -/
def AFpol : Bool → Typ → Typ → Prop
  | true, F, B => AF F B
  | false, F, B => AF B F

theorem AFpol_arr_dom {ok : Bool} {Fp Fq Bp Bq : Typ} (h : AFpol (!ok) Fp Bp) :
    AFpol ok (Arr Fp Fq) (Arr Bp Bq) := by
  cases ok
  · exact AF_arr_dom (p2 := Fp) (p1 := Bp) h
  · exact AF_arr_dom (p2 := Bp) (p1 := Fp) h

theorem AFpol_arr_cod {ok : Bool} {Fp Fq Bp Bq : Typ} (h : AFpol ok Fq Bq) :
    AFpol ok (Arr Fp Fq) (Arr Bp Bq) := by
  cases ok
  · exact AF_arr_cod (q1 := Bq) (q2 := Fq) h
  · exact AF_arr_cod (q1 := Fq) (q2 := Bq) h

theorem AFpol_all_dom {ok : Bool} {Fp Fq Bp Bq : Typ} (h : AFpol (!ok) Fp Bp) :
    AFpol ok (All Fp Fq) (All Bp Bq) := by
  cases ok
  · exact AF_all_dom (p2 := Fp) (p1 := Bp) h
  · exact AF_all_dom (p2 := Bp) (p1 := Fp) h

theorem AFpol_all_cod {ok : Bool} {Fp Fq Bp Bq : Typ} (h : AFpol ok Fq Bq) :
    AFpol ok (All Fp Fq) (All Bp Bq) := by
  cases ok
  · exact AF_all_cod (q1 := Bq) (q2 := Fq) h
  · exact AF_all_cod (q1 := Fq) (q2 := Bq) h

/-! ## The hit lemma -/

/-- `hitTyp` with the variable window moved out by `m` (for an annotation used `m` type binders
further in, i.e. shifted `m` times). `hitG ok d 0 k = hitTyp ok d k`. -/
def hitG (okLeft : Bool) (d m k : Nat) : Typ → Bool
  | Top => false
  | TVar n => if n < k then false
      else if okLeft then (m + 1 ≤ n - k && n - k ≤ m + d) else n - k == m
  | Arr p q => hitG (!okLeft) d m k p || hitG okLeft d m k q
  | All p q => hitG (!okLeft) d m k p || hitG okLeft d m (k + 1) q

theorem hitTyp_hitG (ok : Bool) (d k : Nat) (s : Typ) : hitTyp ok d k s = hitG ok d 0 k s := by
  induction s generalizing ok k with
  | Top => rfl
  | TVar n => simp [hitTyp, hitG]
  | Arr p q ihp ihq => simp [hitTyp, hitG, ihp, ihq]
  | All p q ihp ihq => simp [hitTyp, hitG, ihp, ihq]

theorem hitG_tshift {ok : Bool} {d m : Nat} {s : Typ} {k : Nat} (h : hitG ok d m k s = true) :
    hitG ok d (m + 1) k (tshift k s) = true := by
  induction s generalizing ok k with
  | Top => simp [hitG] at h
  | TVar n =>
    by_cases hn : n < k
    · simp [hitG, hn] at h
    · have hk : k ≤ n := by omega
      have hn' : ¬ 1 + n < k := by omega
      cases ok <;> simp [hitG, tshift, hn, hk, hn'] at h ⊢ <;> omega
  | Arr p q ihp ihq =>
    simp only [hitG, Bool.or_eq_true, tshift] at h ⊢
    rcases h with h | h
    · exact Or.inl (ihp h)
    · exact Or.inr (ihq h)
  | All p q ihp ihq =>
    simp only [hitG, Bool.or_eq_true, tshift] at h ⊢
    rw [Nat.add_comm 1 k]
    rcases h with h | h
    · exact Or.inl (ihp h)
    · exact Or.inr (ihq h)

theorem hitG_shiftN {ok : Bool} {d : Nat} {q : Typ} (h : hitTyp ok d 0 q = true) :
    ∀ m, hitG ok d m 0 (shiftN m q) = true
  | 0 => by rwa [hitTyp_hitG] at h
  | m + 1 => hitG_tshift (hitG_shiftN h m)

/-- **The leaf lemma, lifted.** If `hitG ok d m k s`, the input-side (`tsubst s (m+d+k) A`) and
reduct-side (`tsubst s (m+k) A`) types compare false at every fuel, in the direction `ok`. -/
theorem hit_false {d m : Nat} (hd : 1 ≤ d) : ∀ (s : Typ) (ok : Bool) (k : Nat) (A : Typ),
    hitG ok d m k s = true → fvGe (m + d + k) 0 A = true →
    AFpol ok (tsubst s (m + d + k) A) (tsubst s (m + k) A)
  | Top, _, _, _, h, _ => by simp [hitG] at h
  | TVar n, ok, k, A, h, hA => by
    by_cases hn : n < k
    · simp [hitG, hn] at h
    · cases ok with
      | true =>
        simp only [hitG, hn, ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h
        have hb1 : ¬ n < m + k := by omega
        have hb2 : ¬ n = m + k := by omega
        show AF _ _
        simp only [tsubst, hb1, hb2, ite_false]
        by_cases hf : n < m + d + k
        · simp only [hf, ite_true]
          exact AF_tvar (by rw [show n - 1 + 1 = n by omega]; simp [fvGe])
        · have hf2 : n = m + d + k := by omega
          simp only [hf2, Nat.lt_irrefl, ite_false, ite_true]
          refine AF_tvar (fvGe_mono ?_ hA)
          omega
      | false =>
        simp only [hitG, hn, ite_false, Bool.false_eq_true, beq_iff_eq] at h
        have hb : n = m + k := by omega
        have hf : n < m + d + k := by omega
        show AF _ _
        have hf' : m + k < m + d + k := by omega
        simp only [tsubst, hb, hf', Nat.lt_irrefl, ite_false, ite_true]
        refine AF_tvar (fvGe_mono ?_ hA)
        omega
  | Arr p q, ok, k, A, h, hA => by
    simp only [hitG, Bool.or_eq_true] at h
    simp only [tsubst]
    rcases h with h | h
    · exact AFpol_arr_dom (hit_false hd p (!ok) k A h hA)
    · exact AFpol_arr_cod (hit_false hd q ok k A h hA)
  | All p q, ok, k, A, h, hA => by
    simp only [hitG, Bool.or_eq_true] at h
    rw [tsubst_all', tsubst_all']
    rcases h with h | h
    · exact AFpol_all_dom (hit_false hd p (!ok) k A h hA)
    · have hA' : fvGe (m + d + (k + 1)) 0 (tshift 0 A) = true := fvGe_tshift hA
      have := hit_false hd q ok (k + 1) (tshift 0 A) h hA'
      rw [show m + d + (k + 1) = m + d + k + 1 by omega,
        show m + (k + 1) = m + k + 1 by omega] at this
      exact AFpol_all_cod this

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

theorem getTyp_app_none {f : Nat} {e : Env} {t1 t2 : Term} (h : getTyp f e t1 = none) :
    getTyp f e (App t1 t2) = none := by
  simp [getTyp, h]

theorem getTyp_tapp_none {f : Nat} {e : Env} {t1 : Term} {U : Typ} (h : getTyp f e t1 = none) :
    getTyp f e (TApp t1 U) = none := by
  simp [getTyp, h]

theorem promoteTVar_nonvar {f : Nat} {e : Env} {T X : Typ} (hT : ∀ n, T ≠ TVar n)
    (h : promoteTVar f e T = some X) : X = T := by
  cases f with
  | zero => simp [promoteTVar] at h
  | succ f =>
    rw [promoteTVar.eq_3 _ _ _ (by simp) (fun _ n _ h' => hT n h')] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h; exact h.symm

theorem promoteTVar_nonvar_cases (f : Nat) (e : Env) {T : Typ} (hT : ∀ n, T ≠ TVar n) :
    promoteTVar (f + 1) e T = none ∨ promoteTVar (f + 1) e T = some T := by
  rw [promoteTVar.eq_3 _ _ _ (by simp) (fun _ n _ h' => hT n h')]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ## Promotion of a shifted type argument -/

/-- In an environment `eb` that has `d` type binders above `e` (and any term binders), the
promotion of `shiftN d T` follows `T`'s promotion in `e`: it fails or gives its `shiftN d`. -/
theorem promote_shiftN {e eb : Env} {d : Nat}
    (hB : ∀ n, getBound eb (n + d) = (getBound e n).map (shiftN d)) :
    ∀ (f : Nat) (T X : Typ), promoteTVar f e T = some X → ∀ f', f ≤ f' →
      promoteTVar f' eb (shiftN d T) = none ∨ promoteTVar f' eb (shiftN d T) = some (shiftN d X)
  | 0, _, _, h, _, _ => by simp [promoteTVar] at h
  | f + 1, T, X, h, f', hf => by
    obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
    cases T with
    | TVar n =>
      cases hb : getBound e n with
      | none => simp [promoteTVar, hb] at h
      | some ty' =>
        simp only [promoteTVar, hb] at h
        rw [shiftN_tvar]
        simp only [promoteTVar, hB n, hb, Option.map_some]
        exact promote_shiftN hB f ty' X h f'' (by omega)
    | Top =>
      have hX := promoteTVar_nonvar (fun n h => by cases h) h
      subst hX
      exact promoteTVar_nonvar_cases f'' eb (shiftN_ne_tvar (fun n h => by cases h) d)
    | Arr p q =>
      have hX := promoteTVar_nonvar (fun n h => by cases h) h
      subst hX
      exact promoteTVar_nonvar_cases f'' eb (shiftN_ne_tvar (fun n h => by cases h) d)
    | All p q =>
      have hX := promoteTVar_nonvar (fun n h => by cases h) h
      subst hX
      exact promoteTVar_nonvar_cases f'' eb (shiftN_ne_tvar (fun n h => by cases h) d)

/-! ## Elimination chains -/

/-- Follow the codomains of `s` through the applications `es` (type applications: `none`). -/
def follow : Typ → List Bool → Option Typ
  | s, [] => some s
  | Arr _ q, true :: es => follow q es
  | _, _ => none

theorem follow_nil (s : Typ) : follow s [] = some s := by cases s <;> rfl

theorem follow_snoc_true : ∀ (es : List Bool) (s q : Typ), follow s (es ++ [true]) = some q →
    ∃ p, follow s es = some (Arr p q)
  | [], s, q, h => by
    cases s <;> simp [follow] at h
    subst h; exact ⟨_, rfl⟩
  | b :: es, s, q, h => by
    cases s <;> cases b <;> simp [follow] at h
    exact follow_snoc_true es _ q h

theorem follow_snoc_false : ∀ (es : List Bool) (s q : Typ), follow s (es ++ [false]) ≠ some q
  | [], s, q, h => by cases s <;> simp [follow] at h
  | b :: es, s, q, h => by
    cases s <;> cases b <;> simp [follow] at h
    exact follow_snoc_false es _ q h

theorem headElims_app_inv {t1 t2 : Term} {i : Nat} {es : List Bool}
    (h : headElims (App t1 t2) = some (i, es)) :
    ∃ es1, headElims t1 = some (i, es1) ∧ es = es1 ++ [true] := by
  cases h1 : headElims t1 with
  | none => simp [headElims, h1] at h
  | some p =>
    obtain ⟨j, es1⟩ := p
    simp only [headElims, h1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨es1, rfl, rfl⟩

theorem headElims_tapp_inv {t1 : Term} {U : Typ} {i : Nat} {es : List Bool}
    (h : headElims (TApp t1 U) = some (i, es)) :
    ∃ es1, headElims t1 = some (i, es1) ∧ es = es1 ++ [false] := by
  cases h1 : headElims t1 with
  | none => simp [headElims, h1] at h
  | some p =>
    obtain ⟨j, es1⟩ := p
    simp only [headElims, h1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨es1, rfl, rfl⟩

/-- The type of an elimination chain headed by a variable of type `g s`, for a map `g` that
commutes with `Arr`: `g` of the codomain reached by `follow`. -/
theorem getTyp_chain (g : Typ → Typ) (hg : ∀ p q, g (Arr p q) = Arr (g p) (g q)) {i f : Nat}
    {e : Env} {s : Typ} (hv : getVar e i = some (g s)) :
    ∀ (w : Term) (es : List Bool) (q R : Typ), headElims w = some (i, es) →
      follow s es = some q → getTyp f e w = some R → R = g q
  | Var j, es, q, R, hh, hf, hR => by
    simp only [headElims, Option.some.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    rw [follow_nil, Option.some.injEq] at hf
    subst hf
    simp only [getTyp] at hR
    split at hR
    · rw [hv, Option.some.injEq] at hR; exact hR.symm
    · simp at hR
  | App w1 arg, es, q, R, hh, hf, hR => by
    obtain ⟨es1, h1, rfl⟩ := headElims_app_inv hh
    obtain ⟨p, hp⟩ := follow_snoc_true es1 s q hf
    obtain ⟨T1, T11, hT1, hpro⟩ := getTyp_app_inv hR
    have := getTyp_chain g hg hv w1 es1 (Arr p q) T1 h1 hp hT1
    rw [this, hg] at hpro
    have h2 := promoteTVar_nonvar (fun n h => by cases h) hpro
    simp only [Typ.Arr.injEq] at h2
    exact h2.2
  | TApp w1 U, es, q, R, hh, hf, _ => by
    obtain ⟨es1, _, rfl⟩ := headElims_tapp_inv hh
    exact absurd hf (follow_snoc_false es1 s q)
  | Abs _ _, _, _, _, hh, _, _ => by simp [headElims] at hh
  | TAbs _ _, _, _, _, hh, _, _ => by simp [headElims] at hh

/-- An elimination chain contains its prefix chains; if a prefix has no type, nor has the chain. -/
theorem chain_prefix {i : Nat} : ∀ (w : Term) (es es' : List Bool),
    headElims w = some (i, es ++ es') → ∃ w', headElims w' = some (i, es) ∧
      (∀ f e, getTyp f e w' = none → getTyp f e w = none) ∧ (es' = [] → w' = w) := by
  intro w
  induction w with
  | Var j =>
    intro es es' hh
    simp only [headElims, Option.some.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, h2⟩ := hh
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h2.symm
    exact ⟨Var j, by simp [headElims], fun _ _ h => h, fun _ => rfl⟩
  | App w1 arg ih1 _ =>
    intro es es' hh
    rcases List.eq_nil_or_concat es' with h0 | ⟨L, b, rfl⟩
    · subst h0
      exact ⟨App w1 arg, by simpa using hh, fun _ _ h => h, fun _ => rfl⟩
    · obtain ⟨es1, h1, he⟩ := headElims_app_inv hh
      rw [List.concat_eq_append, ← List.append_assoc] at he
      obtain ⟨rfl, _⟩ := List.append_inj' he rfl
      obtain ⟨w', hw', hnone, _⟩ := ih1 es L h1
      exact ⟨w', hw', fun f e h => getTyp_app_none (hnone f e h), fun h => by simp at h⟩
  | TApp w1 U ih1 =>
    intro es es' hh
    rcases List.eq_nil_or_concat es' with h0 | ⟨L, b, rfl⟩
    · subst h0
      exact ⟨TApp w1 U, by simpa using hh, fun _ _ h => h, fun _ => rfl⟩
    · obtain ⟨es1, h1, he⟩ := headElims_tapp_inv hh
      rw [List.concat_eq_append, ← List.append_assoc] at he
      obtain ⟨rfl, _⟩ := List.append_inj' he rfl
      obtain ⟨w', hw', hnone, _⟩ := ih1 es L h1
      exact ⟨w', hw', fun f e h => getTyp_tapp_none (hnone f e h), fun h => by simp at h⟩
  | Abs _ _ _ => intro _ _ hh; simp [headElims] at hh
  | TAbs _ _ _ => intro _ _ hh; simp [headElims] at hh

theorem headElims_snoc {w : Term} {i : Nat} {es : List Bool} {b : Bool}
    (h : headElims w = some (i, es ++ [b])) :
    (b = true ∧ ∃ w1 arg, w = App w1 arg ∧ headElims w1 = some (i, es)) ∨
      (b = false ∧ ∃ w1 U, w = TApp w1 U ∧ headElims w1 = some (i, es)) := by
  cases w with
  | Var _ => simp [headElims] at h
  | App w1 arg =>
    obtain ⟨es1, h1, he⟩ := headElims_app_inv h
    obtain ⟨rfl, hb⟩ := List.append_inj' he rfl
    simp only [List.cons.injEq, and_true] at hb
    exact Or.inl ⟨hb, w1, arg, rfl, h1⟩
  | TApp w1 U =>
    obtain ⟨es1, h1, he⟩ := headElims_tapp_inv h
    obtain ⟨rfl, hb⟩ := List.append_inj' he rfl
    simp only [List.cons.injEq, and_true] at hb
    exact Or.inr ⟨hb, w1, U, rfl, h1⟩
  | Abs _ _ => simp [headElims] at h
  | TAbs _ _ => simp [headElims] at h

/-- The last disjunct of `elimHit`, at an elimination `b` of `TVar 0` followed by `es`. -/
def tvarElim (pa : Option Typ) (tnt : Bool) (b : Bool) (es : List Bool) : Bool :=
  (if b then appBlocked pa else tappBlocked pa) || (es.isEmpty && tnt && topResult pa b)

/-- `elimHit` follows the codomains to a final `hitTyp`, or to an elimination of `TVar 0`. -/
theorem elimHit_decomp {pa : Option Typ} {d : Nat} {tnt : Bool} :
    ∀ (es : List Bool) (s : Typ), elimHit pa d tnt s es = true →
      ∃ es1 q, follow s es1 = some q ∧
        ((es = es1 ∧ hitTyp false d 0 q = true) ∨
          (q = TVar 0 ∧ ∃ b es3, es = es1 ++ b :: es3 ∧ tvarElim pa tnt b es3 = true))
  | [], s, h => ⟨[], s, follow_nil s, Or.inl ⟨rfl, by simpa [elimHit] using h⟩⟩
  | c :: es, s, h => by
    cases s with
    | Arr p q =>
      cases c with
      | true =>
        simp only [elimHit] at h
        obtain ⟨es1, q', hf, hc⟩ := elimHit_decomp es q h
        refine ⟨true :: es1, q', by simpa [follow] using hf, ?_⟩
        rcases hc with ⟨rfl, hq⟩ | ⟨hq, b, es3, rfl, ht⟩
        · exact Or.inl ⟨rfl, hq⟩
        · exact Or.inr ⟨hq, b, es3, rfl, ht⟩
      | false => simp [elimHit] at h
    | TVar n =>
      cases n with
      | zero =>
        refine ⟨[], TVar 0, rfl, Or.inr ⟨rfl, c, es, rfl, ?_⟩⟩
        cases c <;> simpa [elimHit, tvarElim] using h
      | succ n => cases c <;> simp [elimHit] at h
    | Top => cases c <;> simp [elimHit] at h
    | All _ _ => cases c <;> simp [elimHit] at h

/-! ## The step on the spine -/

theorem stepOr_abs (s : Typ) (t : Term) :
    fromMaybe (Abs s t) (pstep (Abs s t)) = Abs s (fromMaybe t (pstep t)) := by
  cases hs : pstep t <;> simp [pstep, hs, fromMaybe]

theorem stepOr_tabs (s : Typ) (t : Term) :
    fromMaybe (TAbs s t) (pstep (TAbs s t)) = TAbs s (fromMaybe t (pstep t)) := by
  cases hs : pstep t <;> simp [pstep, hs, fromMaybe]

theorem stepOr_app {t1 t2 : Term} (hne : ∀ a b, t1 ≠ Abs a b) :
    fromMaybe (App t1 t2) (pstep (App t1 t2)) =
      App (fromMaybe t1 (pstep t1)) (fromMaybe t2 (pstep t2)) := by
  rw [pstep.eq_3 _ _ (fun a b h => hne a b h)]
  cases pstep t1 <;> cases pstep t2 <;> rfl

theorem stepOr_tapp {t : Term} {U : Typ} (hne : ∀ a b, t ≠ TAbs a b) :
    fromMaybe (TApp t U) (pstep (TApp t U)) = TApp (fromMaybe t (pstep t)) U := by
  rw [pstep.eq_6 _ _ (fun a b h => hne a b h)]
  cases pstep t <;> rfl

/-- Stepping and (buggy) type substitution keep an elimination chain's head and eliminations. -/
theorem headElims_reduct {i : Nat} : ∀ (u : Term) (es : List Bool), headElims u = some (i, es) →
    ∀ c A, headElims (substTyp (fromMaybe u (pstep u)) c A) = some (i, es)
  | Var j, es, h, c, A => by
    have hp : pstep (Var j) = none := rfl
    simpa [hp, fromMaybe, substTyp, headElims] using h
  | App t1 t2, es, h, c, A => by
    obtain ⟨es1, h1, rfl⟩ := headElims_app_inv h
    have hne : ∀ a b, t1 ≠ Abs a b := fun a b he => by subst he; simp [headElims] at h1
    rw [stepOr_app hne]
    simp only [substTyp, headElims, headElims_reduct t1 es1 h1 c A, Option.map_some]
  | TApp t1 U, es, h, c, A => by
    obtain ⟨es1, h1, rfl⟩ := headElims_tapp_inv h
    have hne : ∀ a b, t1 ≠ TAbs a b := fun a b he => by subst he; simp [headElims] at h1
    rw [stepOr_tapp hne]
    simp only [substTyp, headElims, headElims_reduct t1 es1 h1 c A, Option.map_some]
  | Abs _ _, _, h, _, _ => by simp [headElims] at h
  | TAbs _ _, _, h, _, _ => by simp [headElims] at h

/-! ## The invariant along the spine -/

/-- At a spine position under `d` spine type binders (inside `TApp (TAbs B body) a` in `e`): each
term binder of `xs` (annotation `s`, `ds` spine type binders above it) has type `shiftN (d - ds) s`
in the input's environment `ef` and `shiftN (d - ds) (tsubst s 0 (shiftN ds a))` in the reduct's
environment `eb`; and `eb`'s bounds past the `d` spine binders are `e`'s, shifted `d` times. -/
def Inv (a : Typ) (e : Env) (d : Nat) (xs : List (Typ × Nat)) (ef eb : Env) : Prop :=
  (∀ i s ds, lookupAnn xs i = some (s, ds) → ds ≤ d ∧ getVar ef i = some (shiftN (d - ds) s) ∧
    getVar eb i = some (shiftN (d - ds) (tsubst s 0 (shiftN ds a)))) ∧
  (∀ n, getBound eb (n + d) = (getBound e n).map (shiftN d))

theorem Inv_init (a : Typ) (e : Env) (B : Typ) : Inv a e 0 [] (EBound e B) e := by
  refine ⟨fun i s ds h => by simp [lookupAnn] at h, fun n => ?_⟩
  cases getBound e n <;> rfl

theorem Inv_abs {a : Typ} {e : Env} {d : Nat} {xs : List (Typ × Nat)} {ef eb : Env} (s : Typ)
    (h : Inv a e d xs ef eb) :
    Inv a e d ((s, d) :: xs) (EVar ef s) (EVar eb (tsubst s 0 (shiftN d a))) := by
  obtain ⟨hv, hb⟩ := h
  refine ⟨fun i s' ds hl => ?_, fun n => by simp [getBound, hb n]⟩
  cases i with
  | zero =>
    simp only [lookupAnn, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    simp [getVar, shiftN]
  | succ i =>
    simp only [lookupAnn] at hl
    obtain ⟨h1, h2, h3⟩ := hv i s' ds hl
    exact ⟨h1, by simpa [getVar] using h2, by simpa [getVar] using h3⟩

theorem Inv_tabs {a : Typ} {e : Env} {d : Nat} {xs : List (Typ × Nat)} {ef eb : Env} (s S : Typ)
    (h : Inv a e d xs ef eb) : Inv a e (d + 1) xs (EBound ef s) (EBound eb S) := by
  obtain ⟨hv, hb⟩ := h
  refine ⟨fun i s' ds hl => ?_, fun n => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hv i s' ds hl
    have hd : d + 1 - ds = (d - ds) + 1 := by omega
    refine ⟨by omega, ?_, ?_⟩
    · simp only [getVar, h2, hd, shiftN]
    · simp only [getVar, h3, hd, shiftN]
  · have hn : n + (d + 1) ≠ 0 := by omega
    simp only [getBound, hn, ite_false, show n + (d + 1) - 1 = n + d by omega, hb n]
    cases getBound e n <;> rfl

/-! ## The tail of the spine: an elimination chain -/

theorem notTop_ne {I : Typ} (h : notTop (some I) = true) : I ≠ Top := by
  intro hI; subst hI; simp [notTop] at h

/-- Case 3 of b: the spine ends in an elimination chain headed by a spine term binder. -/
theorem tail_false {a : Typ} {e : Env} {u : Term} {d : Nat} {xs : List (Typ × Nat)} {ef eb : Env}
    {Tu : Typ} (hinv : Inv a e d xs ef eb) (hTu : getTyp 40 ef u = some Tu) {i : Nat}
    {es : List Bool} (hh : headElims u = some (i, es)) {s : Typ} {ds : Nat}
    (hl : lookupAnn xs i = some (s, ds)) (hds : 1 ≤ ds)
    (hel : elimHit (promoteTVar 40 e a) ds (notTop (some (tsubst Tu d (shiftN d a)))) s es = true)
    (R : Typ) (hR : getTyp 1000 eb (substTyp (fromMaybe u (pstep u)) 0 (shiftN d a)) = some R) :
    AF R (tsubst Tu d (shiftN d a)) := by
  obtain ⟨hdd, hvf, hvb⟩ := hinv.1 i s ds hl
  obtain ⟨m, rfl⟩ : ∃ m, d = m + ds := ⟨d - ds, by omega⟩
  rw [show m + ds - ds = m by omega] at hvf hvb
  have hw := headElims_reduct u es hh 0 (shiftN (m + ds) a)
  -- the two sides' types of a chain, read through `follow`
  let gb : Typ → Typ := fun t => shiftN m (tsubst t 0 (shiftN ds a))
  have hgb : ∀ p q, gb (Arr p q) = Arr (gb p) (gb q) := fun p q => by
    simp only [gb, tsubst, shiftN_arr]
  have hgf : ∀ p q, shiftN m (Arr p q) = Arr (shiftN m p) (shiftN m q) := shiftN_arr m
  obtain ⟨es1, q, hf, hc⟩ := elimHit_decomp es s hel
  rcases hc with ⟨hes, hq⟩ | ⟨rfl, b, es3, rfl, ht⟩
  · -- the final type has a result-position hit
    rw [hes] at hh hw
    have hTu' := getTyp_chain (shiftN m) hgf hvf u es1 q Tu hh hf hTu
    have hR' := getTyp_chain gb hgb hvb _ es1 q R hw hf hR
    subst hTu' hR'
    have hk := hit_false hds (shiftN m q) false 0 (shiftN (m + ds) a) (hitG_shiftN hq m)
      (by simpa using fvGe_shiftN (m + ds) a)
    simp only [AFpol, Nat.add_zero] at hk
    simp only [gb]
    rw [shiftN_tsubst, shiftN_add, Nat.zero_add]
    exact hk
  · -- the substituted variable `TVar 0` is eliminated
    obtain ⟨w2, hw2, hnone, hlast⟩ := chain_prefix _ (es1 ++ [b]) es3
      (by simpa only [List.append_assoc, List.singleton_append] using hw)
    -- the eliminated term has type `shiftN (m + ds) a` in the reduct (if any)
    have hA : ∀ w1 X, headElims w1 = some (i, es1) → getTyp 1000 eb w1 = some X →
        X = shiftN (m + ds) a := fun w1 X h1 hX => by
      have := getTyp_chain gb hgb hvb w1 es1 (TVar 0) X h1 hf hX
      simp only [gb, tsubst, Nat.lt_irrefl, ite_false, ite_true, shiftN_add] at this
      exact this
    cases hX0 : promoteTVar 40 e a with
    | none =>
      rw [hX0] at ht
      cases b <;> simp [tvarElim, appBlocked, tappBlocked, topResult] at ht
    | some X0 =>
      rw [hX0] at ht
      -- the reduct's promotion of `shiftN (m + ds) a` is a shift of `a`'s promotion
      have hpro : ∀ Y, promoteTVar 1000 eb (shiftN (m + ds) a) = some Y →
          Y = shiftN (m + ds) X0 := fun Y hY => by
        rcases promote_shiftN hinv.2 40 a X0 hX0 1000 (by omega) with h | h
        · rw [h] at hY; cases hY
        · rw [h] at hY; exact (Option.some.inj hY).symm
      obtain ⟨R2, hR2⟩ : ∃ R2, getTyp 1000 eb w2 = some R2 := by
        cases h : getTyp 1000 eb w2 with
        | none => rw [hnone _ _ h] at hR; cases hR
        | some R2 => exact ⟨R2, rfl⟩
      rcases headElims_snoc hw2 with ⟨rfl, w1, arg, rfl, h1⟩ | ⟨rfl, w1, U, rfl, h1⟩
      · -- an application of `shiftN (m + ds) a`
        obtain ⟨T1, T11, hT1, hp⟩ := getTyp_app_inv hR2
        rw [hA w1 T1 h1 hT1] at hp
        have hY := hpro _ hp
        cases X0 with
        | Arr p q =>
          rw [shiftN_arr] at hY
          simp only [Typ.Arr.injEq] at hY
          cases q <;> simp [tvarElim, appBlocked, topResult] at ht
          obtain ⟨rfl, htnt⟩ := ht
          rw [← hlast rfl, hR2, Option.some.injEq] at hR
          rw [← hR, hY.2, shiftN_top]
          exact AF_top (notTop_ne htnt)
        | Top => rw [shiftN_top] at hY; cases hY
        | TVar n => rw [shiftN_tvar] at hY; cases hY
        | All p q =>
          obtain ⟨p', q', h'⟩ := shiftN_all (m + ds) p q
          rw [h'] at hY; cases hY
      · -- a type application of `shiftN (m + ds) a`
        obtain ⟨T1, T11, T12, hT1, hp, hR2e⟩ := getTyp_tapp_inv hR2
        rw [hA w1 T1 h1 hT1] at hp
        have hY := hpro _ hp
        cases X0 with
        | All p q =>
          cases q <;> simp [tvarElim, tappBlocked, topResult] at ht
          obtain ⟨rfl, htnt⟩ := ht
          obtain ⟨p', h'⟩ := shiftN_all_top (m + ds) p
          rw [h'] at hY
          simp only [Typ.All.injEq] at hY
          rw [← hlast rfl, hR2, Option.some.injEq] at hR
          rw [← hR, hR2e, hY.2]
          exact AF_top (notTop_ne htnt)
        | Top => rw [shiftN_top] at hY; cases hY
        | TVar n => rw [shiftN_tvar] at hY; cases hY
        | Arr p q => rw [shiftN_arr] at hY; cases hY

/-- The non-binder case of `spineHit`, unfolded. -/
theorem tail_spine {a : Typ} {e : Env} {u : Term} {d : Nat} {xs : List (Typ × Nat)} {ef eb : Env}
    {Tu : Typ} (hinv : Inv a e d xs ef eb) (hTu : getTyp 40 ef u = some Tu)
    (hs : (match headElims u with
      | some (i, es) => match lookupAnn xs i with
        | some (s, ds) => decide (1 ≤ ds) &&
            elimHit (promoteTVar 40 e a) ds (notTop (some (tsubst Tu d (shiftN d a)))) s es
        | none => false
      | none => false) = true)
    (R : Typ) (hR : getTyp 1000 eb (substTyp (fromMaybe u (pstep u)) 0 (shiftN d a)) = some R) :
    AF R (tsubst Tu d (shiftN d a)) := by
  split at hs
  · rename_i i es hh
    split at hs
    · rename_i s ds hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      exact tail_false hinv hTu hh hl hs.1 hs.2 R hR
    · simp at hs
  · simp at hs

/-! ## The spine and the prefix -/

/-- Along the spine of the instantiated body: if `spineHit` holds, the reduct's type (if any) is
surely not below the input's type at that position. -/
theorem spine_false (a : Typ) (e : Env) : ∀ (u : Term) (d : Nat) (xs : List (Typ × Nat))
    (ef eb : Env) (Tu : Typ), Inv a e d xs ef eb → getTyp 40 ef u = some Tu →
    spineHit (promoteTVar 40 e a) d xs (some (tsubst Tu d (shiftN d a))) u = true →
    ∀ R, getTyp 1000 eb (substTyp (fromMaybe u (pstep u)) 0 (shiftN d a)) = some R →
      AF R (tsubst Tu d (shiftN d a))
  | Abs s t, d, xs, ef, eb, Tu, hinv, hTu, hs, R, hR => by
    obtain ⟨Tt, hTt, rfl⟩ := getTyp_abs_inv hTu
    rw [stepOr_abs] at hR
    simp only [substTyp] at hR
    obtain ⟨R', hR', rfl⟩ := getTyp_abs_inv hR
    simp only [tsubst]
    simp only [spineHit, tsubst, peelTyp, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hs
    rcases hs with ⟨hd, hh⟩ | hs
    · have hk := hit_false hd s true 0 (shiftN d a) (by rwa [hitTyp_hitG] at hh)
        (by simpa using fvGe_shiftN d a)
      simp only [AFpol, Nat.zero_add, Nat.add_zero] at hk
      exact AF_arr_dom hk
    · exact AF_arr_cod (spine_false a e t d ((s, d) :: xs) _ _ Tt (Inv_abs s hinv) hTt hs R' hR')
  | TAbs s t, d, xs, ef, eb, Tu, hinv, hTu, hs, R, hR => by
    obtain ⟨Tt, hTt, rfl⟩ := getTyp_tabs_inv hTu
    rw [stepOr_tabs] at hR
    simp only [substTyp] at hR
    obtain ⟨R', hR', rfl⟩ := getTyp_tabs_inv hR
    rw [tsubst_all']
    rw [tsubst_all'] at hs
    simp only [spineHit, peelTyp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases hs with ⟨hd, hh⟩ | hs
    · have hk := hit_false hd s true 0 (shiftN d a) (by rwa [hitTyp_hitG] at hh)
        (by simpa using fvGe_shiftN d a)
      simp only [AFpol, Nat.zero_add, Nat.add_zero] at hk
      exact AF_all_dom hk
    · exact AF_all_cod (spine_false a e t (d + 1) xs _ _ Tt (Inv_tabs s _ hinv) hTt hs R' hR')
  | Var j, d, xs, ef, eb, Tu, hinv, hTu, hs, R, hR => by
    rw [spineHit.eq_3 _ _ _ _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)] at hs
    exact tail_spine hinv hTu hs R hR
  | App t1 t2, d, xs, ef, eb, Tu, hinv, hTu, hs, R, hR => by
    rw [spineHit.eq_3 _ _ _ _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)] at hs
    exact tail_spine hinv hTu hs R hR
  | TApp t1 U, d, xs, ef, eb, Tu, hinv, hTu, hs, R, hR => by
    rw [spineHit.eq_3 _ _ _ _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)] at hs
    exact tail_spine hinv hTu hs R hR

/-- Below the binder prefix: if `redexHit` holds, the input steps and the reduct's type (if any) is
surely not below the input's type. -/
theorem prefix_false : ∀ (t : Term) (e : Env) (T : Typ), redexHit e (some T) t = true →
    getTyp 40 e t = some T → ∃ t', pstep t = some t' ∧ ∀ R, getTyp 1000 e t' = some R → AF R T
  | Abs s t, e, T, hh, hT => by
    obtain ⟨T1, hT1, rfl⟩ := getTyp_abs_inv hT
    obtain ⟨t', ht', hAF⟩ := prefix_false t (EVar e s) T1 (by simpa [redexHit, peelTyp] using hh) hT1
    refine ⟨Abs s t', by simp [pstep, ht'], fun R hR => ?_⟩
    obtain ⟨R1, hR1, rfl⟩ := getTyp_abs_inv hR
    exact AF_arr_cod (hAF R1 hR1)
  | TAbs s t, e, T, hh, hT => by
    obtain ⟨T1, hT1, rfl⟩ := getTyp_tabs_inv hT
    obtain ⟨t', ht', hAF⟩ :=
      prefix_false t (EBound e s) T1 (by simpa [redexHit, peelTyp] using hh) hT1
    refine ⟨TAbs s t', by simp [pstep, ht'], fun R hR => ?_⟩
    obtain ⟨R1, hR1, rfl⟩ := getTyp_tabs_inv hR
    exact AF_all_cod (hAF R1 hR1)
  | TApp (TAbs B body) a, e, T, hh, hT => by
    obtain ⟨T1, T11, T12, h1, hp, rfl⟩ := getTyp_tapp_inv hT
    obtain ⟨Tb, hTb, rfl⟩ := getTyp_tabs_inv h1
    have h12 := promoteTVar_nonvar (fun n h => by cases h) hp
    simp only [Typ.All.injEq] at h12
    obtain ⟨_, rfl⟩ := h12
    simp only [redexHit] at hh
    exact ⟨_, pstep.eq_5 _ _ _,
      spine_false a e body 0 [] (EBound e B) e T12 (Inv_init a e B) hTb hh⟩
  | Var _, _, _, hh, _ => by simp [redexHit] at hh
  | App _ _, _, _, hh, _ => by simp [redexHit] at hh
  | TApp (Var _) _, _, _, hh, _ => by simp [redexHit] at hh
  | TApp (Abs _ _) _, _, _, hh, _ => by simp [redexHit] at hh
  | TApp (App _ _) _, _, _, hh, _ => by simp [redexHit] at hh
  | TApp (TApp _ _) _, _, _, hh, _ => by simp [redexHit] at hh

/-! ## Bug soundness -/

/-- **BS**: every valid member of b fails `SinglePreserve` on the buggy code. The reduct's check
fails at every fuel, not only at 1000. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  unfold Valid at hv
  unfold member at hm
  obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hv
  rw [hty] at hm
  obtain ⟨t', hst, hAF⟩ := prefix_false x.t .Empty ty hm hty
  unfold P Etna.Holds
  intro hP
  apply hP
  unfold SpecSb_subst_typ_tabs_no_incr.prop_SinglePreserve
  rw [hty]
  dsimp only
  rw [hst]
  simp only [mtypeCheck, typeCheck]
  cases hr : getTyp 1000 .Empty t' with
  | none => rfl
  | some ty' => simp only [hAF ty' hr 1000 .Empty]

end SystemF.Claims.subst_typ_tabs_no_incr.BS
