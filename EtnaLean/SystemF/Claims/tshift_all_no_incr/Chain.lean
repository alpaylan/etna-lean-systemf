import EtnaLean.SystemF.Claims.tshift_all_no_incr.Shape
/-!
# SystemF/tshift_all_no_incr: binder chains and the buggy checker's inversions

A chain of binders `λ:a` / `Λ<:c` (outermost first) in front of a term, as `binderChain` reads
it: `wrapT` builds the term, `wrapY` the type `getTyp` gives it, `ext` / `extB` the typing /
subtyping environment under it, `substCh` its annotations after `substTyp`. Then: `getTyp`,
`substTyp`, `tsubst` and `subCheck` go through a chain binder by binder, `getVar` / `getBound`
through it shift by `shN` (number of `Λ`), and `binderChain` returns such a chain.
-/

namespace SystemF.Claims.tshift_all_no_incr
open SystemF Typ Term Env SystemF.Sb_tshift_all_no_incr

/-! ## Inversions of the buggy `getTyp` and `promoteTVar` -/

theorem getTyp_var {f : Nat} {e : Env} {x : Nat} {T : Typ} (h : getTyp f e (Var x) = some T) :
    getVar e x = some T := by
  simp only [getTyp] at h
  split at h
  · exact h
  · simp at h

theorem getTyp_abs {f : Nat} {e : Env} {a : Typ} {b : Term} {T : Typ}
    (h : getTyp f e (Abs a b) = some T) :
    ∃ Tb, getTyp f (EVar e a) b = some Tb ∧ T = Arr a Tb := by
  simp only [getTyp] at h
  split at h
  · rename_i ty2 h2; simp only [Option.some.injEq] at h; exact ⟨ty2, h2, h.symm⟩
  · simp at h

theorem getTyp_tabs {f : Nat} {e : Env} {c : Typ} {b : Term} {T : Typ}
    (h : getTyp f e (TAbs c b) = some T) :
    ∃ Tb, getTyp f (EBound e c) b = some Tb ∧ T = All c Tb := by
  simp only [getTyp] at h
  split at h
  · rename_i ty2 h2; simp only [Option.some.injEq] at h; exact ⟨ty2, h2, h.symm⟩
  · simp at h

theorem getTyp_tapp {f : Nat} {e : Env} {t : Term} {σ T : Typ}
    (h : getTyp f e (TApp t σ) = some T) :
    ∃ ty a b, getTyp f e t = some ty ∧ promoteTVar f e ty = some (All a b) ∧
      T = tsubst b 0 σ := by
  simp only [getTyp] at h
  split at h
  · rename_i ty hty
    split at h
    · rename_i a b hp
      split at h
      · simp only [Option.some.injEq] at h; exact ⟨ty, a, b, hty, hp, h.symm⟩
      · simp at h
    · simp at h
  · simp at h

theorem promoteTVar_nonvar {f : Nat} {e : Env} {ty r : Typ} (hv : ∀ n, ty ≠ TVar n)
    (h : promoteTVar f e ty = some r) : r = ty := by
  cases f with
  | zero => simp [promoteTVar] at h
  | succ f =>
    cases ty with
    | TVar n => exact absurd rfl (hv n)
    | Top | Arr _ _ | All _ _ =>
      simp only [promoteTVar] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq] at h; exact h.symm

theorem promoteTVar_tvar {f : Nat} {e : Env} {n : Nat} {r : Typ}
    (h : promoteTVar f e (TVar n) = some r) :
    ∃ f' b, f = f' + 1 ∧ getBound e n = some b ∧ promoteTVar f' e b = some r := by
  cases f with
  | zero => simp [promoteTVar] at h
  | succ f =>
    simp only [promoteTVar] at h
    split at h
    · rename_i b hb; exact ⟨f, b, rfl, hb, h⟩
    · simp at h

/-- `getTyp` of `x [σ]` where `x : ∀X<:S. X'` with `X'` a type variable. -/
theorem getTyp_tapp_selfVar {f : Nat} {e : Env} {x : Nat} {σ S T : Typ} {k : Nat}
    (hx : getVar e x = some (All S (TVar k))) (h : getTyp f e (TApp (Var x) σ) = some T) :
    T = tsubst (TVar k) 0 σ := by
  obtain ⟨ty, a, b, hty, hp, rfl⟩ := getTyp_tapp h
  rw [getTyp_var hty] at hx
  cases hx
  have := promoteTVar_nonvar (by simp) hp
  cases this
  rfl

theorem getVar_evar_succ (e : Env) (a : Typ) (p : Nat) : getVar (EVar e a) (p + 1) = getVar e p := by
  simp [getVar]

theorem getVar_ebound (e : Env) (c : Typ) (p : Nat) :
    getVar (EBound e c) p = (getVar e p).map (tshift 0) := by
  simp only [getVar]
  cases getVar e p <;> rfl

theorem getBound_evar (e : Env) (a : Typ) (p : Nat) : getBound (EVar e a) p = getBound e p := by
  simp [getBound]

/-! ## Chains -/

/-- A binder of a chain: `λ:a` or `Λ<:c`. -/
inductive Bnd where
  | lam (a : Typ)
  | tlam (c : Typ)

def wrapT : List Bnd → Term → Term
  | [], e => e
  | .lam a :: ch, e => Abs a (wrapT ch e)
  | .tlam c :: ch, e => TAbs c (wrapT ch e)

def wrapY : List Bnd → Typ → Typ
  | [], e => e
  | .lam a :: ch, e => Arr a (wrapY ch e)
  | .tlam c :: ch, e => All c (wrapY ch e)

/-- The typing environment under the chain. -/
def ext : Env → List Bnd → Env
  | Γ, [] => Γ
  | Γ, .lam a :: ch => ext (EVar Γ a) ch
  | Γ, .tlam c :: ch => ext (EBound Γ c) ch

/-- The subtyping environment under the chain (`subCheck` only binds type variables). -/
def extB : Env → List Bnd → Env
  | D, [] => D
  | D, .lam _ :: ch => extB D ch
  | D, .tlam c :: ch => extB (EBound D c) ch

/-- Number of `Λ` in the chain. -/
def nT : List Bnd → Nat
  | [] => 0
  | .lam _ :: ch => nT ch
  | .tlam _ :: ch => nT ch + 1

/-- Number of `λ` in the chain. -/
def nL : List Bnd → Nat
  | [] => 0
  | .lam _ :: ch => nL ch + 1
  | .tlam _ :: ch => nL ch

/-- The bound of the outermost `Λ`. -/
def firstT : List Bnd → Option Typ
  | [] => none
  | .lam _ :: ch => firstT ch
  | .tlam c :: _ => some c

/-- The chain's annotations after `substTyp _ i u`. -/
def substCh : List Bnd → Nat → Typ → List Bnd
  | [], _, _ => []
  | .lam a :: ch, i, u => .lam (tsubst a i u) :: substCh ch i u
  | .tlam c :: ch, i, u => .tlam (tsubst c i u) :: substCh ch (1 + i) (tshift 0 u)

theorem nT_substCh (ch : List Bnd) (i : Nat) (u : Typ) : nT (substCh ch i u) = nT ch := by
  induction ch generalizing i u with
  | nil => rfl
  | cons b ch ih => cases b <;> simp [substCh, nT, ih]

theorem nL_substCh (ch : List Bnd) (i : Nat) (u : Typ) : nL (substCh ch i u) = nL ch := by
  induction ch generalizing i u with
  | nil => rfl
  | cons b ch ih => cases b <;> simp [substCh, nL, ih]

theorem firstT_substCh (ch : List Bnd) (i : Nat) (u : Typ) :
    firstT (substCh ch i u) = (firstT ch).map (fun c => tsubst c i u) := by
  induction ch generalizing i u with
  | nil => rfl
  | cons b ch ih => cases b <;> simp [substCh, firstT, ih]

theorem nT_of_firstT_none {ch : List Bnd} (h : firstT ch = none) : nT ch = 0 := by
  induction ch with
  | nil => rfl
  | cons b ch ih => cases b <;> simp_all [firstT, nT]

theorem nT_of_firstT_some {ch : List Bnd} {c : Typ} (h : firstT ch = some c) : ∃ k, nT ch = k + 1 := by
  induction ch with
  | nil => simp [firstT] at h
  | cons b ch ih => cases b <;> simp_all [firstT, nT]

theorem getTyp_wrapT {f : Nat} {Γ : Env} (ch : List Bnd) (e : Term) {T : Typ}
    (h : getTyp f Γ (wrapT ch e) = some T) :
    ∃ Te, getTyp f (ext Γ ch) e = some Te ∧ T = wrapY ch Te := by
  induction ch generalizing Γ T with
  | nil => exact ⟨T, h, rfl⟩
  | cons b ch ih =>
    cases b with
    | lam a =>
      obtain ⟨Tb, hb, rfl⟩ := getTyp_abs h
      obtain ⟨Te, he, rfl⟩ := ih hb
      exact ⟨Te, he, rfl⟩
    | tlam c =>
      obtain ⟨Tb, hb, rfl⟩ := getTyp_tabs h
      obtain ⟨Te, he, rfl⟩ := ih hb
      exact ⟨Te, he, rfl⟩

theorem substTyp_wrapT (ch : List Bnd) (e : Term) (i : Nat) (u : Typ) :
    substTyp (wrapT ch e) i u = wrapT (substCh ch i u) (substTyp e (i + nT ch) (shN (nT ch) u)) := by
  induction ch generalizing i u with
  | nil => rfl
  | cons b ch ih =>
    cases b with
    | lam a => simp [wrapT, substTyp, substCh, nT, ih]
    | tlam c =>
      simp only [wrapT, substTyp, substCh, nT, ih, shN_succ']
      congr 3; omega

theorem tsubst_wrapY (ch : List Bnd) (X : Typ) (i : Nat) (u : Typ) :
    tsubst (wrapY ch X) i u = wrapY (substCh ch i u) (tsubst X (i + nT ch) (shN (nT ch) u)) := by
  induction ch generalizing i u with
  | nil => rfl
  | cons b ch ih =>
    cases b with
    | lam a => simp [wrapY, tsubst, substCh, nT, ih]
    | tlam c =>
      simp only [wrapY, tsubst, substCh, nT, ih, shN_succ']
      congr 3; omega

theorem subCheck_wrapY (ch : List Bnd) (X' X : Typ) :
    ∀ D, (∀ g, subCheck g (extB D ch) X' X = false) →
      ∀ g, subCheck g D (wrapY ch X') (wrapY ch X) = false := by
  induction ch with
  | nil => exact fun D h => h
  | cons b ch ih =>
    intro D h g
    cases g with
    | zero => simp [subCheck]
    | succ g =>
      cases b with
      | lam a => simp [wrapY, subCheck, ih D h g]
      | tlam c => simp [wrapY, subCheck, ih (EBound D c) h g]

theorem getVar_ext (ch : List Bnd) (Γ : Env) (p : Nat) :
    getVar (ext Γ ch) (nL ch + p) = (getVar Γ p).map (shN (nT ch)) := by
  induction ch generalizing Γ p with
  | nil => simp [ext, nL, nT, shN]
  | cons b ch ih =>
    cases b with
    | lam a =>
      simp only [ext, nL, nT]
      rw [show nL ch + 1 + p = nL ch + (p + 1) by omega, ih, getVar_evar_succ]
    | tlam c =>
      simp only [ext, nL, nT, ih, getVar_ebound]
      cases getVar Γ p <;> simp [shN_succ']

theorem getBound_extB (ch : List Bnd) (D : Env) (i : Nat) :
    getBound (extB D ch) (i + nT ch) = (getBound D i).map (shN (nT ch)) := by
  induction ch generalizing D i with
  | nil => simp [extB, nT, shN]
  | cons b ch ih =>
    cases b with
    | lam a => simp only [extB, nT, ih]
    | tlam c =>
      simp only [extB, nT]
      rw [show i + (nT ch + 1) = (i + 1) + nT ch by omega, ih, getBound_ebound_succ]
      cases getBound D i <;> simp [shN_succ']

theorem BndInvAt.extB {m : Nat} {bs : List Typ} {D : Env} (h : BndInvAt m bs D) (ch : List Bnd) :
    BndInvAt (m + nT ch) bs (extB D ch) := by
  induction ch generalizing D m with
  | nil => exact h
  | cons b ch ih =>
    cases b with
    | lam a => exact ih h
    | tlam c =>
      have := ih (h.ebound c)
      simp only [nT]
      rwa [show m + (nT ch + 1) = m + 1 + nT ch by omega]

theorem getBound_extB_firstT {ch : List Bnd} {c : Typ} (h : firstT ch = some c) (D : Env) :
    getBound (extB D ch) (nT ch - 1) = some (shN (nT ch) c) := by
  induction ch generalizing D with
  | nil => simp [firstT] at h
  | cons b ch ih =>
    cases b with
    | lam a => exact ih h D
    | tlam c' =>
      simp only [firstT, Option.some.injEq] at h
      subst h
      simp only [extB, nT, Nat.add_sub_cancel]
      rw [show nT ch = 0 + nT ch by omega, getBound_extB, getBound_ebound_zero]
      simp [shN_succ']

theorem pstep_wrapT (ch : List Bnd) (e : Term) (h : pstep e = none) : pstep (wrapT ch e) = none := by
  induction ch with
  | nil => exact h
  | cons b ch ih => cases b <;> simp [wrapT, pstep, ih]

theorem binderChain_spec (body : Term) : ∀ l d e, binderChain body = (l, d, e) →
    ∃ ch, body = wrapT ch e ∧ nL ch = l ∧ firstT ch = d := by
  induction body with
  | Abs a b ih =>
    intro l d e h
    rcases hb : binderChain b with ⟨l', d', e'⟩
    simp only [binderChain, hb, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨ch, rfl, rfl, rfl⟩ := ih l' d' e' hb
    exact ⟨.lam a :: ch, rfl, rfl, rfl⟩
  | TAbs c b ih =>
    intro l d e h
    rcases hb : binderChain b with ⟨l', d', e'⟩
    simp only [binderChain, hb, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨ch, rfl, rfl, -⟩ := ih l' d' e' hb
    exact ⟨.tlam c :: ch, rfl, rfl, rfl⟩
  | Var _ | App _ _ | TApp _ _ =>
    intro l d e h
    simp only [binderChain, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨[], rfl, rfl, rfl⟩

end SystemF.Claims.tshift_all_no_incr
