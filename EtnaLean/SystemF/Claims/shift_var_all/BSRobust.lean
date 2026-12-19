import EtnaLean.SystemF.Lib.Subst
import EtnaLean.SystemF.Claims.shift_var_all.Pred
import EtnaLean.SystemF.Claims.shift_var_all.Bridge
/-!
# SystemF/shift_var_all, BS: annotations that cannot be applied, robustly

The bug sites of b apply a variable whose type has the wrong head. `Robust forApp E F C` says that
`C` (in `E`) has the wrong head for a term application (`forApp`) or a type application, in a
form that survives the rest of the step:

* the chain of bounds of `C` ends in a quantifier (`forApp`) or an arrow (`Chain`, without
  well-formedness), which survives instantiating a type binder by a subtype of its bound
  (`HeadSub`, from `Sub`); or
* the chain ends in `Top` through binders the step keeps, or reaches a binder the step
  instantiates with `Top` (`TopChain`, with the flags `F` of the type binders of `E`).

At the end of the step no binder is flagged (`F` is all `none`), and then `C` cannot be promoted
to the head the application needs (`Robust.not_promote`). Renamings of type variables (`TRen`:
weakening by a binder, inserting a type binder, inserting binders below) carry all of this
along. `robust_of_wrongHead` converts b's `wrongHead` into `Robust`.
-/

namespace SystemF.Claims.shift_var_all
open SystemF Typ Term Env SystemF.Impl SystemF.Lib

/-- The head constructor of a type: `0` Top, `1` type variable, `2` arrow, `3` quantifier. -/
def headOf : Typ → Nat
  | Top => 0
  | TVar _ => 1
  | Arr _ _ => 2
  | All _ _ => 3

/-- The head that an applied variable's type must not end in: a quantifier for a term
application, an arrow for a type application. -/
def badHead (forApp : Bool) : Nat := if forApp then 3 else 2

/-- The head the application needs. -/
def goodHead (forApp : Bool) : Nat := if forApp then 2 else 3

theorem headOf_eq_one {C : Typ} (h : headOf C = 1) : ∃ n, C = TVar n := by
  cases C <;> simp_all [headOf]

/-- The chain of type-variable bounds from `C` ends in the non-variable type `R`. -/
inductive Chain : Env → Typ → Typ → Prop where
  | stop {E : Env} {C : Typ} : headOf C ≠ 1 → Chain E C C
  | step {E : Env} {n : Nat} {U R : Typ} :
      getBound E n = some U → Chain E U R → Chain E (TVar n) R

/-- Flags of the type binders of an environment, innermost first: `none` for a binder the step
keeps, `some true` / `some false` for one it instantiates with `Top` / with another type. -/
abbrev Flags := List (Option Bool)

/-- b's flags (`none`, or `some A` for a binder instantiated with `A`), abstracted. -/
def flagsOf (fl : List (Option Typ)) : Flags := fl.map (Option.map (· == Top))

/-- The chain of bounds from `C` reaches `Top` through kept binders, or reaches a binder the step
instantiates with `Top`. -/
inductive TopChain : Env → Flags → Typ → Prop where
  | top {E : Env} {F : Flags} : TopChain E F Top
  | keep {E : Env} {F : Flags} {n : Nat} {U : Typ} :
      F[n]? = some none → getBound E n = some U → TopChain E F U → TopChain E F (TVar n)
  | inst {E : Env} {F : Flags} {n : Nat} : F[n]? = some (some true) → TopChain E F (TVar n)

/-- `C` has the wrong head for the application, robustly. -/
def Robust (forApp : Bool) (E : Env) (F : Flags) (C : Typ) : Prop :=
  (∃ R, Chain E C R ∧ headOf R = badHead forApp) ∨ TopChain E F C

/-- The arrow / quantifier heads of the chain of `Q` are also those of the chain of `P` (as for a
subtype `P` of `Q`). -/
def HeadSub (E : Env) (P Q : Typ) : Prop :=
  ∀ R, Chain E Q R → 2 ≤ headOf R → ∃ R', Chain E P R' ∧ headOf R' = headOf R

/-! ## Chains, promotion, subtyping -/

theorem Chain.det {E : Env} {C R1 R2 : Typ} (h1 : Chain E C R1) (h2 : Chain E C R2) : R1 = R2 := by
  induction h1 generalizing R2 with
  | stop hne =>
    cases h2 with
    | stop => rfl
    | step => simp [headOf] at hne
  | step hb _ ih =>
    cases h2 with
    | stop hne => simp [headOf] at hne
    | step hb' h2 => rw [hb] at hb'; cases hb'; exact ih h2

theorem Chain.of_promote {E : Env} {C R : Typ} (h : Promote E C R) : Chain E C R := by
  induction h with
  | tvar hb _ ih => exact Chain.step hb ih
  | other hS _ _ =>
    refine Chain.stop ?_
    intro h1; obtain ⟨n, rfl⟩ := headOf_eq_one h1; exact hS n rfl

theorem Chain.top_eq {E : Env} {R : Typ} (h : Chain E Top R) : R = Top := by
  cases h; rfl

theorem TopChain.chain {E : Env} {F : Flags} {C : Typ} (h : TopChain E F C)
    (hF : ∀ o ∈ F, o = none) : Chain E C Top := by
  induction h with
  | top => exact Chain.stop (by simp [headOf])
  | keep _ hb _ ih => exact Chain.step hb ih
  | inst hn => cases hF _ (List.mem_of_getElem? hn)

/-- With no flagged binder, a robustly wrong head cannot be promoted to the needed head. -/
theorem Robust.not_promote {b : Bool} {E : Env} {F : Flags} {C R : Typ} (h : Robust b E F C)
    (hF : ∀ o ∈ F, o = none) (hp : Promote E C R) : headOf R ≠ goodHead b := by
  have hc := Chain.of_promote hp
  rcases h with ⟨R', h1, h2⟩ | h
  · rw [hc.det h1, h2]; cases b <;> decide
  · rw [hc.det (h.chain hF)]; cases b <;> decide

theorem HeadSub.of_sub {E : Env} {P Q : Typ} (h : Sub E P Q) : HeadSub E P Q := by
  induction h with
  | top =>
    intro R hR h2; rw [hR.top_eq] at h2; simp [headOf] at h2
  | refl => intro R hR _; exact ⟨R, hR, rfl⟩
  | tvar hb _ ih =>
    intro R hR h2
    obtain ⟨R', h1, h3⟩ := ih R hR h2
    exact ⟨R', Chain.step hb h1, h3⟩
  | arr =>
    intro R hR _
    cases hR with
    | stop => exact ⟨_, Chain.stop (by simp [headOf]), rfl⟩
  | all =>
    intro R hR _
    cases hR with
    | stop => exact ⟨_, Chain.stop (by simp [headOf]), rfl⟩

/-! ## Renamings of type variables -/

/-- `E2` (flags `F2`) is `E1` (flags `F1`) with its type variables renamed by `ρ`, types mapped
by `σ`. -/
structure TRen (E1 : Env) (F1 : Flags) (E2 : Env) (F2 : Flags) (ρ : Nat → Nat) (σ : Typ → Typ) :
    Prop where
  tvar : ∀ n, σ (TVar n) = TVar (ρ n)
  head : ∀ T, headOf (σ T) = headOf T
  top : σ Top = Top
  bound : ∀ n, getBound E2 (ρ n) = (getBound E1 n).map σ
  flag : ∀ n, F2[ρ n]? = F1[n]?

namespace TRen
variable {E1 E2 E3 : Env} {F1 F2 F3 : Flags} {ρ ρ' : Nat → Nat} {σ σ' : Typ → Typ}

theorem comp (h1 : TRen E1 F1 E2 F2 ρ σ) (h2 : TRen E2 F2 E3 F3 ρ' σ') :
    TRen E1 F1 E3 F3 (ρ' ∘ ρ) (σ' ∘ σ) where
  tvar n := by simp [Function.comp, h1.tvar, h2.tvar]
  head T := by simp [Function.comp, h1.head, h2.head]
  top := by simp [Function.comp, h1.top, h2.top]
  bound n := by simp [Function.comp, h2.bound, h1.bound, Option.map_map]
  flag n := by simp [Function.comp, h2.flag, h1.flag]

theorem chain (h : TRen E1 F1 E2 F2 ρ σ) {C R : Typ} (hc : Chain E1 C R) :
    Chain E2 (σ C) (σ R) := by
  induction hc with
  | stop hne => exact Chain.stop (by rw [h.head]; exact hne)
  | step hb _ ih => rw [h.tvar]; exact Chain.step (by rw [h.bound, hb]; rfl) ih

theorem unchain (h : TRen E1 F1 E2 F2 ρ σ) {C R : Typ} (hc : Chain E2 (σ C) R) :
    ∃ R0, Chain E1 C R0 ∧ R = σ R0 := by
  generalize hC : σ C = C' at hc
  induction hc generalizing C with
  | stop hne =>
    subst hC
    exact ⟨C, Chain.stop (by rw [← h.head]; exact hne), rfl⟩
  | @step n U R hb _ ih =>
    have h1 : headOf C = 1 := by rw [← h.head, hC]; rfl
    obtain ⟨n0, rfl⟩ := headOf_eq_one h1
    rw [h.tvar] at hC; cases hC
    rw [h.bound] at hb
    cases hb0 : getBound E1 n0 with
    | none => rw [hb0] at hb; cases hb
    | some U0 =>
      rw [hb0] at hb; cases hb
      obtain ⟨R0, h2, h3⟩ := ih rfl
      exact ⟨R0, Chain.step hb0 h2, h3⟩

theorem topChain (h : TRen E1 F1 E2 F2 ρ σ) {C : Typ} (hc : TopChain E1 F1 C) :
    TopChain E2 F2 (σ C) := by
  induction hc with
  | top => rw [h.top]; exact TopChain.top
  | keep hf hb _ ih =>
    rw [h.tvar]; exact TopChain.keep (by rw [h.flag, hf]) (by rw [h.bound, hb]; rfl) ih
  | inst hf => rw [h.tvar]; exact TopChain.inst (by rw [h.flag, hf])

theorem robust (h : TRen E1 F1 E2 F2 ρ σ) {b : Bool} {C : Typ} (hr : Robust b E1 F1 C) :
    Robust b E2 F2 (σ C) := by
  rcases hr with ⟨R, h1, h2⟩ | h1
  · exact Or.inl ⟨σ R, h.chain h1, by rw [h.head, h2]⟩
  · exact Or.inr (h.topChain h1)

theorem headSub (h : TRen E1 F1 E2 F2 ρ σ) {P Q : Typ} (hs : HeadSub E1 P Q) :
    HeadSub E2 (σ P) (σ Q) := by
  intro R hR h2
  obtain ⟨R0, h3, rfl⟩ := h.unchain hR
  rw [h.head] at h2 ⊢
  obtain ⟨R1, h4, h5⟩ := hs R0 h3 h2
  exact ⟨σ R1, h.chain h4, by rw [h.head, h5]⟩

/-- Weakening by a term binder. -/
theorem evar (E : Env) (F : Flags) (T : Typ) : TRen E F (EVar E T) F id id where
  tvar _ := rfl
  head _ := rfl
  top := rfl
  bound n := by simp
  flag _ := rfl

theorem tshift_head (k : Nat) (T : Typ) : headOf (tshift k T) = headOf T := by
  cases T with
  | TVar n => rw [tshift_tvar]; split <;> rfl
  | _ => rfl

/-- Weakening by a type binder (flag `o`). -/
theorem ebound (E : Env) (F : Flags) (T : Typ) (o : Option Bool) :
    TRen E F (EBound E T) (o :: F) Nat.succ (tshift 0) where
  tvar n := by simp [tshift_tvar]
  head T := tshift_head 0 T
  top := rfl
  bound n := by simp
  flag _ := rfl

end TRen

/-! ## From b's `wrongHead` -/

theorem topChain_of_topChainFixed (f : Nat) (e : Env) (fl : List (Option Typ)) (T : Typ)
    (h : topChainFixed f e fl T = true) : TopChain e (flagsOf fl) T := by
  induction f generalizing T with
  | zero => simp [topChainFixed] at h
  | succ f ih =>
    cases T with
    | Top => exact TopChain.top
    | TVar n =>
      simp only [topChainFixed, getBound_eq] at h
      split at h
      · rename_i hn
        split at h
        · rename_i U hU
          exact TopChain.keep (by simp [flagsOf, hn]) hU (ih U h)
        · cases h
      · rename_i hn
        exact TopChain.inst (by simp [flagsOf, hn])
      · cases h
    | Arr => simp [topChainFixed] at h
    | All => simp [topChainFixed] at h

theorem robust_of_wrongHead (b : Bool) (c : Typ) (ec : Env) (fl : List (Option Typ))
    (h : wrongHead b c ec fl = true) : Robust b ec (flagsOf fl) c := by
  cases c with
  | Top => exact Or.inr TopChain.top
  | All A B =>
    simp only [wrongHead] at h
    subst h
    exact Or.inl ⟨_, Chain.stop (by simp [headOf]), rfl⟩
  | Arr A B =>
    simp only [wrongHead, Bool.not_eq_true'] at h
    subst h
    exact Or.inl ⟨_, Chain.stop (by simp [headOf]), rfl⟩
  | TVar n =>
    simp only [wrongHead, Bool.or_eq_true, promoteTVar_eq] at h
    rcases h with h | h
    · exact Or.inr (topChain_of_topChainFixed 40 ec fl _ h)
    · split at h
      · rename_i A B hp
        subst h
        exact Or.inl ⟨_, Chain.of_promote (promote_of_promoteTVar hp), rfl⟩
      · rename_i A B hp
        simp only [Bool.not_eq_true'] at h
        subst h
        exact Or.inl ⟨_, Chain.of_promote (promote_of_promoteTVar hp), rfl⟩
      · cases h

end SystemF.Claims.shift_var_all
