import EtnaLean.SystemF.Claims.get_bound_no_shift.Pred
/-!
# SystemF/get_bound_no_shift: bug soundness

Every valid member fails `SinglePreserve` on the buggy code. This file uses only the buggy code's
definitions (`SystemF.Sb_get_bound_no_shift`), no `Lib` theorem.

A member is `W[(ΛX<:B0. V[ΛY<:bnd. λy:Y. u]) [A]]` (`W`, `V` chains of term and type abstractions,
`V` with `k` type abstractions). The input's type and the reduct's type have the same constructors
along `W`, `V`, the `∀Y<:bnd'. Y → _` of the bounded use, and the path through `E` (the result part
of `bnd`) to the leaf picked by `resultMentions`; `subCheck` is an `&&` at every `Arr`/`All`, so it is
false as soon as it is false at that leaf (`tmap_leaf`). Fuel never helps the reduct: running out
of fuel makes `subCheck` false too. The two sides of the `E` part are written with `tmap` (a map
over the variables of a type, by binder depth), so that `E[k := A]` (an arrow bound) and
`E[k+1 := A][0 := c]` (a `∀` bound) are handled by one leaf argument (`resultMentions_bad`).
In the argument-slot case (`argSlotBreaks`) the reduct does not type-check at all (`getTyp` is
`none`): its own application check becomes `Y <: A'` with `A'` not `Y`, and `Y`'s (unshifted)
bound is of the other kind than `A'`.
-/

namespace SystemF.Claims.get_bound_no_shift
open SystemF Typ Term Env SystemF.Sb_get_bound_no_shift

/-! ## Types: iterated shifts, a variable map, heads -/

/-- `tshift 0` applied `d` times. -/
def shiftN : Nat → Typ → Typ
  | 0, X => X
  | d + 1, X => tshift 0 (shiftN d X)

/-- Replace every variable `TVar i` under `d` binders (counted from the starting depth) by `f d i`. -/
def tmap (f : Nat → Nat → Typ) : Nat → Typ → Typ
  | _, Top => Top
  | d, TVar i => f d i
  | d, Arr a b => Arr (tmap f d a) (tmap f d b)
  | d, All a b => All (tmap f d a) (tmap f (d + 1) b)

/-- The variable map of `tsubst _ k X`: at depth `d`, `TVar (k + d)` becomes `X` shifted `d`
times, the variables above it go down by one. -/
def substF (k : Nat) (X : Typ) (d i : Nat) : Typ :=
  if i < k + d then TVar i else if i = k + d then shiftN d X else TVar (i - 1)

theorem substF_lt {k d i : Nat} (X : Typ) (h : i < k + d) : substF k X d i = TVar i := by
  simp [substF, h]

theorem substF_eq (k d : Nat) (X : Typ) : substF k X d (k + d) = shiftN d X := by
  simp [substF]

theorem substF_gt {k d i : Nat} (X : Typ) (h : k + d < i) : substF k X d i = TVar (i - 1) := by
  simp [substF, Nat.not_lt.mpr (Nat.le_of_lt h), Nat.ne_of_gt h]

theorem tsubst_eq_tmap (E : Typ) (k d : Nat) (X : Typ) :
    tsubst E (k + d) (shiftN d X) = tmap (substF k X) d E := by
  induction E generalizing d with
  | Top => rfl
  | TVar i => rfl
  | Arr a b iha ihb => simp only [tsubst, tmap, iha, ihb]
  | All a b iha ihb =>
    have h : 1 + (k + d) = k + (d + 1) := by omega
    simp only [tsubst, tmap, iha, h]
    exact congrArg _ (ihb (d + 1))

theorem tsubst_eq_tmap0 (E : Typ) (k : Nat) (X : Typ) : tsubst E k X = tmap (substF k X) 0 E :=
  tsubst_eq_tmap E k 0 X

theorem tmap_tmap (f g : Nat → Nat → Typ) (E : Typ) (d : Nat) :
    tmap g d (tmap f d E) = tmap (fun d i => tmap g d (f d i)) d E := by
  induction E generalizing d <;> simp_all [tmap]

theorem shiftN_tvar (d i : Nat) : shiftN d (TVar i) = TVar (i + d) := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [shiftN, ih, tshift]; simp; omega

/-- The head constructor of a type. -/
def hd : Typ → Typ
  | Top => Top
  | TVar _ => TVar 0
  | Arr _ _ => Arr Top Top
  | All _ _ => All Top Top

theorem hd_tshift (x : Nat) (T : Typ) : hd (tshift x T) = hd T := by
  cases T with
  | TVar y => simp only [tshift]; split <;> rfl
  | _ => rfl

theorem hd_shiftN (d : Nat) (T : Typ) : hd (shiftN d T) = hd T := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [shiftN, hd_tshift, ih]

theorem hd_tmap {T : Typ} (f : Nat → Nat → Typ) (d : Nat) (h : notTVar T = true) :
    hd (tmap f d T) = hd T := by
  cases T <;> simp_all [notTVar, tmap, hd]

theorem notTVar_hd (T : Typ) : notTVar T = notTVar (hd T) := by cases T <;> rfl

/-- `B` (an arrow or a quantified type) can never be a subtype of `R`: `R` is a type variable or a
type of the other kind. -/
def clash : Typ → Typ → Bool
  | Arr _ _, TVar _ => true
  | Arr _ _, All _ _ => true
  | All _ _, TVar _ => true
  | All _ _, Arr _ _ => true
  | _, _ => false

theorem clash_hd (B R : Typ) : clash B R = clash (hd B) (hd R) := by
  cases B <;> cases R <;> rfl

theorem clash_of_kindClash {B A : Typ} (h : kindClash B A = true) : clash B A = true := by
  cases B <;> cases A <;> simp_all [kindClash, clash]

/-! ## `subCheck` on the leaves -/

theorem subCheck_zero (e : Env) (S T : Typ) : subCheck 0 e S T = false := by
  simp [subCheck]

theorem subCheck_arr (m : Nat) (e : Env) (a b c d : Typ) :
    subCheck (m + 1) e (Arr a b) (Arr c d) = (subCheck m e c a && subCheck m e b d) := by
  simp [subCheck]

theorem subCheck_all (m : Nat) (e : Env) (a b c d : Typ) :
    subCheck (m + 1) e (All a b) (All c d) = (subCheck m e c a && subCheck m (EBound e c) b d) := by
  simp [subCheck]

/-- A type that is not a variable is never below a variable. -/
theorem subCheck_notTVar_tvar {L : Typ} (m : Nat) (e : Env) (i : Nat) (h : notTVar L = true) :
    subCheck m e L (TVar i) = false := by
  cases m with
  | zero => rfl
  | succ m => cases L <;> simp_all [notTVar, subCheck]

theorem subCheck_clash {B R : Typ} (m : Nat) (e : Env) (h : clash B R = true) :
    subCheck m e B R = false := by
  cases m with
  | zero => rfl
  | succ m => cases B <;> cases R <;> simp_all [clash, subCheck]

/-- `TVar i <: R` fails when `R` is not `TVar i` and `TVar i`'s bound (as `getBound` returns it)
clashes with `R`. -/
theorem subCheck_tvar_clash {B R : Typ} (m : Nat) (e : Env) (i : Nat)
    (hb : getBound e i = some B) (hc : clash B R = true) (hne : R ≠ TVar i) :
    subCheck m e (TVar i) R = false := by
  cases m with
  | zero => rfl
  | succ m =>
    cases R with
    | Top => cases B <;> simp [clash] at hc
    | TVar y =>
      have : i ≠ y := fun h => hne (h ▸ rfl)
      simp [subCheck, this, hb, subCheck_clash m e hc]
    | Arr a b => simp [subCheck, hb, subCheck_clash m e hc]
    | All a b => simp [subCheck, hb, subCheck_clash m e hc]

/-! ## Walking down to the leaf -/

/-- `subCheck` in orientation `o` (`true`: `L <: R`, `false`: `R <: L`). -/
def orient (o : Bool) (m : Nat) (e : Env) (L R : Typ) : Bool :=
  if o then subCheck m e L R else subCheck m e R L

/-- If `TVar (n + d)` occurs in `E` at polarity `pos`, and the two variable maps give a failing
pair at every such leaf, then `subCheck` fails on the two images of `E`: the path to the leaf has
the same constructors on both sides, and `subCheck` is an `&&` at each of them. Arrow domains and
`∀` bounds swap the sides, as they flip the polarity. `Q` is what is known about the environment
at depth `d` (it survives the `EBound` that `subCheck` adds under each `∀`). -/
theorem tmap_leaf (fL fR : Nat → Nat → Typ) (Q : Nat → Env → Prop)
    (hQ : ∀ d e B, Q d e → Q (d + 1) (EBound e B)) (s : Bool) (n : Nat)
    (hleaf : ∀ d m e, Q d e → orient s m e (fL d (n + d)) (fR d (n + d)) = false) :
    ∀ (E : Typ) (pos : Bool) (d : Nat), occursAt pos (n + d) E = true →
      ∀ m e, Q d e → orient (pos == s) m e (tmap fL d E) (tmap fR d E) = false := by
  intro E
  induction E with
  | Top => intro pos d h; simp [occursAt] at h
  | TVar i =>
    intro pos d h m e hq
    simp only [occursAt, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa [tmap] using hleaf d m e hq
  | Arr a b iha ihb =>
    intro pos d h m e hq
    cases m with
    | zero => simp [orient, subCheck_zero]
    | succ m =>
      simp only [occursAt, Bool.or_eq_true] at h
      simp only [tmap, orient, subCheck_arr]
      rcases h with h | h
      · have := iha (!pos) d h m e hq
        cases pos <;> cases s <;> simp_all [orient]
      · have := ihb pos d h m e hq
        cases pos <;> cases s <;> simp_all [orient]
  | All a b iha ihb =>
    intro pos d h m e hq
    cases m with
    | zero => simp [orient, subCheck_zero]
    | succ m =>
      simp only [occursAt, Bool.or_eq_true] at h
      simp only [tmap, orient, subCheck_all]
      rcases h with h | h
      · have := iha (!pos) d h m e hq
        cases pos <;> cases s <;> simp_all [orient]
      · have h1 := ihb pos (d + 1) h m (EBound e (tmap fR d a)) (hQ _ _ _ hq)
        have h2 := ihb pos (d + 1) h m (EBound e (tmap fL d a)) (hQ _ _ _ hq)
        cases pos <;> cases s <;> simp_all [orient]

/-- The four `resultMentions` cases. The reduct's side `fL` and the input's side `fR` of `E` read
the redex's variable `X` (`TVar (n + d)` at depth `d`) and the variable `W` just outside it
(`TVar (n + 1 + d)`) as follows: `X` is `A`'s image on the reduct's side (same head as `A`) and the
variable `TVar (k + d)` on the input's side; `W` is `TVar (k + d)` on the reduct's side and `A`
shifted on the input's side. `Ybnd` is the bound of `Y`, at index `0` of the environment. -/
theorem resultMentions_bad (A Ybnd bnd E : Typ) (k n : Nat) (fL fR : Nat → Nat → Typ) (e : Env)
    (hbnd : hd Ybnd = hd bnd) (hbnd' : clash bnd (TVar 0) = true)
    (hX : ∀ d, fR d (n + d) = TVar (k + d) ∧ (notTVar A = true → hd (fL d (n + d)) = hd A))
    (hW : ∀ d, fL d (n + 1 + d) = TVar (k + d) ∧ fR d (n + 1 + d) = shiftN d (shiftN (k + 1) A))
    (hmen : resultMentions (k == 0) n bnd A E = true) :
    ∀ m, subCheck m (EBound e Ybnd) (tmap fL 0 E) (tmap fR 0 E) = false := by
  intro m
  have hY0 : getBound (EBound e Ybnd) 0 = some Ybnd := by simp [getBound]
  let Q : Nat → Env → Prop := fun d e => getBound e d = some Ybnd
  have hQ : ∀ d e B, Q d e → Q (d + 1) (EBound e B) := by
    intro d e B h; simpa [Q, getBound] using h
  have hclash : ∀ R, hd R = hd A → kindClash bnd A = true → clash Ybnd R = true := by
    intro R hR hk
    rw [clash_hd, hbnd, hR, ← clash_hd]; exact clash_of_kindClash hk
  simp only [resultMentions, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmen
  rcases hmen with ((⟨hocc, hA⟩ | ⟨⟨hocc, hk⟩, hkc⟩) | ⟨⟨hocc, hk⟩, hA⟩) | ⟨hocc, hA⟩
  · -- `X` covariant, `A` not a variable: `A' <: TVar`.
    have := tmap_leaf fL fR (fun _ _ => True) (by simp) true n (by
      intro d m e _
      rw [(hX d).1]
      simp only [orient, ite_true]
      exact subCheck_notTVar_tvar m e _ (by rw [notTVar_hd, (hX d).2 hA, ← notTVar_hd]; exact hA))
      E true 0 hocc m (EBound e Ybnd) trivial
    simpa [orient] using this
  · -- `X` contravariant, direct, kinds clash: `Y <: A'` through `Y`'s bound.
    subst hk
    have := tmap_leaf fL fR Q hQ false n (by
      intro d m e hq
      have hA : notTVar A = true := by cases bnd <;> cases A <;> simp_all [kindClash, notTVar]
      have hL := (hX d).2 hA
      rw [(hX d).1]
      simp only [orient, Bool.false_eq_true, ite_false, Nat.zero_add]
      refine subCheck_tvar_clash m e d hq (hclash _ hL hkc) ?_
      intro h; rw [h] at hL; cases A <;> simp_all [hd, notTVar])
      E false 0 hocc m (EBound e Ybnd) hY0
    simpa [orient] using this
  · -- `W` covariant, direct, `A` a variable or of the other kind: `Y <: A'` through `Y`'s bound.
    subst hk
    have := tmap_leaf fL fR Q hQ true (n + 1) (by
      intro d m e hq
      rw [(hW d).1, (hW d).2]
      simp only [orient, ite_true, Nat.zero_add]
      cases hA' : notTVar A
      · -- `A = TVar i`
        cases A with
        | TVar i =>
          rw [shiftN_tvar, shiftN_tvar]
          refine subCheck_tvar_clash m e d hq ?_ (by simp only [ne_eq, Typ.TVar.injEq]; omega)
          rw [clash_hd, hbnd]; rw [clash_hd] at hbnd'; exact hbnd'
        | _ => simp [notTVar] at hA'
      · simp only [hA', Bool.not_true, Bool.false_eq_true, false_or] at hA
        have hR : hd (shiftN d (shiftN (0 + 1) A)) = hd A := by rw [hd_shiftN, hd_shiftN]
        refine subCheck_tvar_clash m e d hq (hclash _ hR hA) ?_
        intro h; rw [h] at hR; cases A <;> simp_all [hd, notTVar])
      E true 0 hocc m (EBound e Ybnd) hY0
    simpa [orient] using this
  · -- `W` contravariant, `A` not a variable: `A' <: TVar`.
    have := tmap_leaf fL fR (fun _ _ => True) (by simp) false (n + 1) (by
      intro d m e _
      rw [(hW d).1, (hW d).2]
      simp only [orient, Bool.false_eq_true, ite_false]
      exact subCheck_notTVar_tvar m e _ (by rw [notTVar_hd, hd_shiftN, hd_shiftN, ← notTVar_hd]; exact hA))
      E false 0 hocc m (EBound e Ybnd) trivial
    simpa [orient] using this

/-- The argument-slot case: the reduct's application check `Y <: A'` (`A'` = `A` shifted `k`
times) fails through `Y`'s bound. -/
theorem argSlot_bad {k : Nat} {A Ybnd bnd : Typ} (hbnd : hd Ybnd = hd bnd)
    (hbnd' : clash bnd (TVar 0) = true) (h : argSlotBreaks k bnd A = true) :
    clash Ybnd (shiftN k A) = true ∧ shiftN k A ≠ TVar 0 := by
  have hcl : ∀ R, hd R = hd A → kindClash bnd A = true → clash Ybnd R = true := by
    intro R hR hk
    rw [clash_hd, hbnd, hR, ← clash_hd]; exact clash_of_kindClash hk
  cases A with
  | TVar i =>
    simp only [argSlotBreaks, decide_eq_true_eq] at h
    rw [shiftN_tvar]
    refine ⟨?_, by simp only [ne_eq, Typ.TVar.injEq]; omega⟩
    rw [clash_hd, hbnd]; rw [clash_hd] at hbnd'; exact hbnd'
  | _ =>
    simp only [argSlotBreaks] at h
    refine ⟨hcl _ (hd_shiftN _ _) h, fun he => ?_⟩
    have h3 := congrArg hd he
    rw [hd_shiftN] at h3
    simp [hd] at h3

/-! ## Inverting the buggy checker -/

theorem getTyp_abs_some {f : Nat} {e : Env} {ty : Typ} {t : Term} {T : Typ}
    (h : getTyp f e (Abs ty t) = some T) : ∃ R, getTyp f (EVar e ty) t = some R ∧ T = Arr ty R := by
  simp only [getTyp] at h
  split at h
  · rename_i R hR; cases h; exact ⟨R, hR, rfl⟩
  · simp at h

theorem getTyp_tabs_some {f : Nat} {e : Env} {ty : Typ} {t : Term} {T : Typ}
    (h : getTyp f e (TAbs ty t) = some T) : ∃ R, getTyp f (EBound e ty) t = some R ∧ T = All ty R := by
  simp only [getTyp] at h
  split at h
  · rename_i R hR; cases h; exact ⟨R, hR, rfl⟩
  · simp at h

theorem getTyp_var_some {f : Nat} {e : Env} {x : Nat} {T : Typ}
    (h : getTyp f e (Var x) = some T) : getVar e x = some T := by
  simp only [getTyp] at h
  split at h
  · exact h
  · simp at h

theorem getTyp_app_some {f : Nat} {e : Env} {t1 t2 : Term} {T : Typ}
    (h : getTyp f e (App t1 t2) = some T) :
    ∃ T1 D, getTyp f e t1 = some T1 ∧ promoteTVar f e T1 = some (Arr D T) ∧
      ∃ T2, getTyp f e t2 = some T2 ∧ subCheck f e T2 D = true := by
  simp only [getTyp] at h
  split at h
  · simp at h
  · rename_i T1 h1
    split at h
    · rename_i D R hp
      split at h
      · rename_i T2 h2
        split at h
        · rename_i hs; cases h; exact ⟨T1, D, h1, hp, T2, h2, hs⟩
        · simp at h
      · simp at h
    · simp at h

theorem getTyp_tapp_some {f : Nat} {e : Env} {t1 : Term} {S T : Typ}
    (h : getTyp f e (TApp t1 S) = some T) :
    ∃ T1 D E, getTyp f e t1 = some T1 ∧ promoteTVar f e T1 = some (All D E) ∧
      subCheck f e S D = true ∧ T = tsubst E 0 S := by
  simp only [getTyp] at h
  split at h
  · rename_i T1 h1
    split at h
    · rename_i D E hp
      split at h
      · rename_i hs; cases h; exact ⟨T1, D, E, h1, hp, hs, rfl⟩
      · simp at h
    · simp at h
  · simp at h

theorem promoteTVar_notTVar {f : Nat} {e : Env} {T R : Typ} (hT : notTVar T = true)
    (h : promoteTVar f e T = some R) : R = T := by
  cases f with
  | zero => simp [promoteTVar] at h
  | succ f =>
    cases T with
    | TVar y => simp [notTVar] at hT
    | _ => simp only [promoteTVar] at h; split at h <;> simp_all

/-- Inside a bounded use, `y : Y` with `Y`'s bound `B` (unshifted). -/
theorem getTyp_y {f : Nat} {Δ : Env} {B T : Typ}
    (h : getTyp f (EVar (EBound Δ B) (TVar 0)) (Var 0) = some T) : T = TVar 0 := by
  have := getTyp_var_some h
  simp [getVar] at this
  exact this.symm

theorem promote_y {f : Nat} {Δ : Env} {B R : Typ} (hB : notTVar B = true)
    (h : promoteTVar f (EVar (EBound Δ B) (TVar 0)) (TVar 0) = some R) : R = B := by
  cases f with
  | zero => simp [promoteTVar] at h
  | succ f =>
    simp only [promoteTVar, getBound, ite_true] at h
    exact promoteTVar_notTVar hB h

theorem getBound_y (Δ : Env) (B : Typ) : getBound (EVar (EBound Δ B) (TVar 0)) 0 = some B := by
  simp [getBound]

theorem getTyp_bu_arr {f : Nat} {Δ : Env} {D E T : Typ} {v : Term}
    (h : getTyp f Δ (TAbs (Arr D E) (Abs (TVar 0) (App (Var 0) v))) = some T) :
    T = All (Arr D E) (Arr (TVar 0) E) ∧
      ∃ Tv, getTyp f (EVar (EBound Δ (Arr D E)) (TVar 0)) v = some Tv ∧
        subCheck f (EVar (EBound Δ (Arr D E)) (TVar 0)) Tv D = true := by
  obtain ⟨R1, h1, rfl⟩ := getTyp_tabs_some h
  obtain ⟨R2, h2, rfl⟩ := getTyp_abs_some h1
  obtain ⟨T1, D', h3, hp, Tv, hv, hs⟩ := getTyp_app_some h2
  have := getTyp_y h3
  subst this
  have := promote_y rfl hp
  simp only [Typ.Arr.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  exact ⟨rfl, Tv, hv, hs⟩

theorem getTyp_bu_all {f : Nat} {Δ : Env} {D E c T : Typ}
    (h : getTyp f Δ (TAbs (All D E) (Abs (TVar 0) (TApp (Var 0) c))) = some T) :
    T = All (All D E) (Arr (TVar 0) (tsubst E 0 c)) ∧
      subCheck f (EVar (EBound Δ (All D E)) (TVar 0)) c D = true := by
  obtain ⟨R1, h1, rfl⟩ := getTyp_tabs_some h
  obtain ⟨R2, h2, rfl⟩ := getTyp_abs_some h1
  obtain ⟨T1, D', E', h3, hp, hs, rfl⟩ := getTyp_tapp_some h2
  have := getTyp_y h3
  subst this
  have := promote_y rfl hp
  simp only [Typ.All.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  exact ⟨rfl, hs⟩

/-! ## The buggy step on members -/

theorem fm_abs (ty : Typ) (t : Term) :
    fromMaybe (Abs ty t) (pstep (Abs ty t)) = Abs ty (fromMaybe t (pstep t)) := by
  rw [pstep.eq_1]; cases pstep t <;> rfl

theorem fm_tabs (ty : Typ) (t : Term) :
    fromMaybe (TAbs ty t) (pstep (TAbs ty t)) = TAbs ty (fromMaybe t (pstep t)) := by
  rw [pstep.eq_4]; cases pstep t <;> rfl

theorem pstep_var (x : Nat) : pstep (Var x) = none := by simp [pstep]

theorem fm_app_y (v : Term) :
    fromMaybe (App (Var 0) v) (pstep (App (Var 0) v)) = App (Var 0) (fromMaybe v (pstep v)) := by
  rw [pstep.eq_3 _ _ (by intro a b h; cases h), pstep_var]; cases pstep v <;> rfl

theorem fm_tapp_y (c : Typ) :
    fromMaybe (TApp (Var 0) c) (pstep (TApp (Var 0) c)) = TApp (Var 0) c := by
  rw [pstep.eq_6 _ _ (by intro a b h; cases h), pstep_var]; rfl

theorem fm_var (x : Nat) : fromMaybe (Var x) (pstep (Var x)) = Var x := by
  rw [pstep_var]; rfl

theorem tsubst_tvar0 (k : Nat) (X : Typ) : tsubst (TVar 0) (1 + k) X = TVar 0 := by
  simp [tsubst]

theorem tsubst_tvar_self (k : Nat) (X : Typ) : tsubst (TVar k) k X = X := by
  simp [tsubst]

/-! ## The bounded use -/

theorem tsubst_arr' (a b : Typ) (k : Nat) (X : Typ) :
    tsubst (Arr a b) k X = Arr (tsubst a k X) (tsubst b k X) := rfl

theorem tsubst_all' (a b : Typ) (k : Nat) (X : Typ) :
    tsubst (All a b) k X = All (tsubst a k X) (tsubst b (1 + k) (tshift 0 X)) := rfl

/-- The leaf argument for an arrow bound `D → E`: the reduct reads `E` as `E[k := X]`, the input
(after the top-level substitution) as `E[k+1 := X↑]`. -/
theorem result_bad_arr {k : Nat} {A D E X : Typ} (hX : shiftN k A = X)
    (hmen : resultMentions (k == 0) k (Arr D E) A E = true) (e : Env) (Yb : Typ)
    (hYb : hd Yb = Arr Top Top) (m : Nat) :
    subCheck m (EBound e Yb) (tsubst E k X) (tsubst E (1 + k) (tshift 0 X)) = false := by
  rw [tsubst_eq_tmap0 E k X, tsubst_eq_tmap0 E (1 + k) (tshift 0 X)]
  refine resultMentions_bad A Yb (Arr D E) E k k _ _ e hYb rfl ?_ ?_ hmen m
  · intro d
    refine ⟨substF_lt _ (show k + d < 1 + k + d by omega), fun _ => ?_⟩
    rw [substF_eq, hd_shiftN, ← hX, hd_shiftN]
  · intro d
    refine ⟨?_, ?_⟩
    · rw [substF_gt X (show k + d < k + 1 + d by omega)]; congr 1; omega
    · rw [show k + 1 + d = 1 + k + d by omega, substF_eq, ← hX]; rfl

/-- The leaf argument for a quantified bound `∀Z<:D. E` used at `c`: the reduct reads the result
as `E[k+1 := X↑][0 := c']`, the input as `E[0 := c][k+1 := X↑]`. -/
theorem result_bad_all {k : Nat} {A D E c X : Typ} (hX : shiftN k A = X)
    (hmen : resultMentions (k == 0) (k + 1) (All D E) A E = true) (e : Env) (Yb : Typ)
    (hYb : hd Yb = All Top Top) (m : Nat) :
    subCheck m (EBound e Yb) (tsubst (tsubst E (1 + k) (tshift 0 X)) 0 (tsubst c (1 + k) (tshift 0 X)))
      (tsubst (tsubst E 0 c) (1 + k) (tshift 0 X)) = false := by
  rw [tsubst_eq_tmap0 (tsubst E (1 + k) (tshift 0 X)) 0 (tsubst c (1 + k) (tshift 0 X)),
    tsubst_eq_tmap0 E (1 + k) (tshift 0 X), tmap_tmap,
    tsubst_eq_tmap0 (tsubst E 0 c) (1 + k) (tshift 0 X), tsubst_eq_tmap0 E 0 c, tmap_tmap]
  refine resultMentions_bad A Yb (All D E) E k (k + 1) _ _ e hYb rfl ?_ ?_ hmen m
  · intro d
    refine ⟨?_, fun hA => ?_⟩
    · show tmap _ d (substF 0 c d (k + 1 + d)) = _
      rw [substF_gt c (show 0 + d < k + 1 + d by omega), tmap,
        substF_lt _ (show k + 1 + d - 1 < 1 + k + d by omega)]
      congr 1; omega
    · show hd (tmap _ d (substF (1 + k) (tshift 0 X) d (k + 1 + d))) = _
      have hnt : notTVar (shiftN d (tshift 0 X)) = true := by
        rw [notTVar_hd, hd_shiftN, hd_tshift, ← hX, hd_shiftN, ← notTVar_hd]; exact hA
      rw [show k + 1 + d = 1 + k + d by omega, substF_eq, hd_tmap _ _ hnt, hd_shiftN, hd_tshift,
        ← hX, hd_shiftN]
  · intro d
    refine ⟨?_, ?_⟩
    · show tmap _ d (substF (1 + k) (tshift 0 X) d (k + 1 + 1 + d)) = _
      rw [substF_gt _ (show 1 + k + d < k + 1 + 1 + d by omega), tmap,
        substF_gt _ (show 0 + d < k + 1 + 1 + d - 1 by omega)]
      congr 1; omega
    · show tmap _ d (substF 0 c d (k + 1 + 1 + d)) = _
      rw [substF_gt c (show 0 + d < k + 1 + 1 + d by omega), tmap,
        show k + 1 + 1 + d - 1 = 1 + k + d by omega, substF_eq, ← hX]; rfl

/-- A bounded use `ΛY<:bnd. λy:Y. u` (`boundedUseMentions`) under `k` type abstractions of the
redex body: the reduct's type (after `X := A`) fails `subCheck` against the input's type (whose
`X` is substituted afterwards, by the top-level `tsubst`), in any environment and at any fuel. -/
theorem boundedUse_bad {k : Nat} {A : Typ} {t : Term} (hbu : boundedUseMentions k A t = true)
    {f1 f2 : Nat} {Δ Δ' : Env} {Tb T' : Typ} (hin : getTyp f1 Δ t = some Tb)
    (hred : getTyp f2 Δ' (substTyp (fromMaybe t (pstep t)) k (shiftN k A)) = some T') :
    ∀ m e, subCheck m e T' (tsubst Tb k (shiftN k A)) = false := by
  intro m e
  generalize hX : shiftN k A = X at hred ⊢
  unfold boundedUseMentions at hbu
  split at hbu
  · -- an arrow bound `D → E`, used as `y v`
    rename_i D E v
    obtain ⟨rfl, -⟩ := getTyp_bu_arr hin
    rw [fm_tabs, fm_abs, fm_app_y] at hred
    simp only [substTyp, tsubst_tvar0] at hred
    obtain ⟨rfl, Tv, hv, hs⟩ := getTyp_bu_arr hred
    simp only [Bool.or_eq_true] at hbu
    rcases hbu with hmen | hslot
    · cases m with
      | zero => rfl
      | succ m =>
        simp only [tsubst_all', tsubst_arr', tsubst_tvar0, subCheck_all]
        cases m with
        | zero => simp [subCheck_zero]
        | succ m =>
          simp only [subCheck_arr]
          rw [result_bad_arr hX hmen e (Arr (tsubst D k X) (tsubst E k X)) rfl m]
          simp
    · simp only [Bool.and_eq_true, beq_iff_eq] at hslot
      obtain ⟨⟨rfl, rfl⟩, hslot⟩ := hslot
      exfalso
      rw [fm_var] at hv
      simp only [substTyp] at hv
      have := getTyp_y hv
      subst this
      rw [tsubst_tvar_self] at hs
      obtain ⟨hc, hne⟩ :=
        argSlot_bad (Ybnd := Arr X (tsubst E k X)) (bnd := Arr (TVar k) E) rfl rfl hslot
      rw [hX] at hc hne
      rw [subCheck_tvar_clash f2 _ 0 (getBound_y _ _) hc hne] at hs
      simp at hs
  · -- a quantified bound `∀Z<:D. E`, used as `y [c]`
    rename_i D E c
    obtain ⟨rfl, -⟩ := getTyp_bu_all hin
    rw [fm_tabs, fm_abs, fm_tapp_y] at hred
    simp only [substTyp, tsubst_tvar0] at hred
    obtain ⟨rfl, hs⟩ := getTyp_bu_all hred
    simp only [Bool.or_eq_true] at hbu
    rcases hbu with hmen | hslot
    · cases m with
      | zero => rfl
      | succ m =>
        simp only [tsubst_all', tsubst_arr', tsubst_tvar0, subCheck_all]
        cases m with
        | zero => simp [subCheck_zero]
        | succ m =>
          simp only [subCheck_arr]
          rw [result_bad_all hX hmen e (All (tsubst D k X) (tsubst E (1 + k) (tshift 0 X))) rfl m]
          simp
    · simp only [Bool.and_eq_true, beq_iff_eq] at hslot
      obtain ⟨⟨rfl, rfl⟩, hslot⟩ := hslot
      exfalso
      rw [tsubst_tvar0, tsubst_tvar_self] at hs
      obtain ⟨hc, hne⟩ := argSlot_bad (Ybnd := All X (tsubst E (1 + k) (tshift 0 X)))
        (bnd := All (TVar k) E) rfl rfl hslot
      rw [hX] at hc hne
      rw [subCheck_tvar_clash f2 _ 0 (getBound_y _ _) hc hne] at hs
      simp at hs
  · simp at hbu

/-- The redex body `V[bounded use]` (`reachesBoundedUse`), with `k` type abstractions passed. -/
theorem reachesBoundedUse_bad (b : Term) : ∀ (k : Nat) (A : Typ), reachesBoundedUse k A b = true →
    ∀ {f1 f2 : Nat} {Δ Δ' : Env} {Tb T' : Typ}, getTyp f1 Δ b = some Tb →
      getTyp f2 Δ' (substTyp (fromMaybe b (pstep b)) k (shiftN k A)) = some T' →
      ∀ m e, subCheck m e T' (tsubst Tb k (shiftN k A)) = false := by
  induction b with
  | Abs ty t ih =>
    intro k A h f1 f2 Δ Δ' Tb T' hin hred m e
    simp only [reachesBoundedUse] at h
    obtain ⟨R, hR, rfl⟩ := getTyp_abs_some hin
    rw [fm_abs] at hred
    simp only [substTyp] at hred
    obtain ⟨R', hR', rfl⟩ := getTyp_abs_some hred
    cases m with
    | zero => rfl
    | succ m => simp only [tsubst, subCheck_arr, ih k A h hR hR' m e, Bool.and_false]
  | TAbs bnd t ih =>
    intro k A h f1 f2 Δ Δ' Tb T' hin hred m e
    simp only [reachesBoundedUse, Bool.or_eq_true] at h
    rcases h with h | h
    · exact boundedUse_bad h hin hred m e
    · obtain ⟨R, hR, rfl⟩ := getTyp_tabs_some hin
      rw [fm_tabs] at hred
      simp only [substTyp] at hred
      obtain ⟨R', hR', rfl⟩ := getTyp_tabs_some hred
      have h1k : 1 + k = k + 1 := Nat.add_comm 1 k
      rw [h1k] at hR'
      cases m with
      | zero => rfl
      | succ m =>
        have h2 := ih (k + 1) A h hR hR' m (EBound e (tsubst bnd k (shiftN k A)))
        simp only [shiftN] at h2
        simp only [tsubst, subCheck_all, h1k, h2, Bool.and_false]
  | _ => intro k A h; simp [reachesBoundedUse] at h

/-- A member (`redexReachesUse`) steps, and its reduct's type (if any) fails `subCheck` against
its own type, in any environment and at any fuel. -/
theorem redexReachesUse_bad (t : Term) : redexReachesUse t = true →
    ∀ {f1 : Nat} {Γ : Env} {T : Typ}, getTyp f1 Γ t = some T →
      ∃ t', pstep t = some t' ∧
        ∀ f2 Γ' T', getTyp f2 Γ' t' = some T' → ∀ m e, subCheck m e T' T = false := by
  induction t with
  | Abs ty t ih =>
    intro h f1 Γ T hin
    simp only [redexReachesUse] at h
    obtain ⟨R, hR, rfl⟩ := getTyp_abs_some hin
    obtain ⟨t'', hp, hbad⟩ := ih h hR
    refine ⟨Abs ty t'', by rw [pstep.eq_1, hp]; rfl, ?_⟩
    intro f2 Γ' T' hred m e
    obtain ⟨R', hR', rfl⟩ := getTyp_abs_some hred
    cases m with
    | zero => rfl
    | succ m => simp only [subCheck_arr, hbad _ _ _ hR' m e, Bool.and_false]
  | TAbs ty t ih =>
    intro h f1 Γ T hin
    simp only [redexReachesUse] at h
    obtain ⟨R, hR, rfl⟩ := getTyp_tabs_some hin
    obtain ⟨t'', hp, hbad⟩ := ih h hR
    refine ⟨TAbs ty t'', by rw [pstep.eq_4, hp]; rfl, ?_⟩
    intro f2 Γ' T' hred m e
    obtain ⟨R', hR', rfl⟩ := getTyp_tabs_some hred
    cases m with
    | zero => rfl
    | succ m => simp only [subCheck_all, hbad _ _ _ hR' m _, Bool.and_false]
  | TApp t1 A _ =>
    cases t1 with
    | TAbs B b =>
      intro h f1 Γ T hin
      simp only [redexReachesUse] at h
      obtain ⟨T1, D, E, h1, hp, -, rfl⟩ := getTyp_tapp_some hin
      obtain ⟨Tb, hb, rfl⟩ := getTyp_tabs_some h1
      have := promoteTVar_notTVar rfl hp
      simp only [Typ.All.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      refine ⟨substTyp (fromMaybe b (pstep b)) 0 A, by rw [pstep.eq_5], ?_⟩
      intro f2 Γ' T' hred m e
      exact reachesBoundedUse_bad b 0 A h hb hred m e
    | _ => intro h; simp [redexReachesUse] at h
  | _ => intro h; simp [redexReachesUse] at h

/-- **BS: PROVED.** On every valid member the buggy code fails `SinglePreserve`: the member steps,
and the reduct either does not type-check at fuel 1000 or gets a type that `subCheck 1000` rejects
against the input's type. -/
theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro x hv hm hP
  unfold Valid at hv
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hv
  obtain ⟨t', hst, hbad⟩ := redexReachesUse_bad x.t hm hT
  unfold P Etna.Holds at hP
  apply hP
  simp only [SpecSb_get_bound_no_shift.prop_SinglePreserve, hT, hst,
    SpecLibSb_get_bound_no_shift.mtypeCheck, typeCheck]
  cases h : getTyp 1000 .Empty t' with
  | none => rfl
  | some T' => simp [hbad 1000 .Empty T' h 1000 .Empty]

end SystemF.Claims.get_bound_no_shift
