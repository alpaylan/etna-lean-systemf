import EtnaLean.SystemF.Lib.SubTrans
/-!
# System F: substitution

1. `Promote` gives a supertype (`Promote.sub`), and a subtype of an arrow (a quantifier) promotes
   to an arrow (a quantifier) related to it (`Sub.arr_inv`, `Sub.all_inv`); hence application and
   type application type-check up to subtyping (`Typed.app_sub`, `Typed.tapp_sub`).
2. Type substitution (`SubstB k P e' e`: `e` is `e'` with the type binding at depth `k` replaced by
   a subtype `P` of its bound): `Sub.substB` (needs transitivity) and `Typed.substB` (the result's
   type is a subtype of the substituted type).
3. Term substitution (`InsV k e e'`: `e'` has the term binding at depth `k`): `Typed.substV`.
-/

namespace SystemF.Lib
open SystemF Typ Term Env SystemF.Impl

/-! ## Equation lemmas for `subst` and `substTyp` -/

theorem subst_var (y x : Nat) (s : Term) :
    subst (Var y) x s = if y < x then Var y else if y = x then s else Var (y - 1) := rfl

@[simp] theorem subst_abs (T : Typ) (t : Term) (x : Nat) (s : Term) :
    subst (Abs T t) x s = Abs T (subst t (x + 1) (shift 0 s)) := by
  simp only [subst, Nat.add_comm]

@[simp] theorem subst_app (t1 t2 : Term) (x : Nat) (s : Term) :
    subst (App t1 t2) x s = App (subst t1 x s) (subst t2 x s) := rfl

@[simp] theorem subst_tabs (T : Typ) (t : Term) (x : Nat) (s : Term) :
    subst (TAbs T t) x s = TAbs T (subst t x (shiftTyp 0 s)) := rfl

@[simp] theorem subst_tapp (t : Term) (T : Typ) (x : Nat) (s : Term) :
    subst (TApp t T) x s = TApp (subst t x s) T := rfl

@[simp] theorem substTyp_var (y x : Nat) (P : Typ) : substTyp (Var y) x P = Var y := rfl

@[simp] theorem substTyp_abs (T : Typ) (t : Term) (x : Nat) (P : Typ) :
    substTyp (Abs T t) x P = Abs (tsubst T x P) (substTyp t x P) := rfl

@[simp] theorem substTyp_app (t1 t2 : Term) (x : Nat) (P : Typ) :
    substTyp (App t1 t2) x P = App (substTyp t1 x P) (substTyp t2 x P) := rfl

@[simp] theorem substTyp_tabs (T : Typ) (t : Term) (x : Nat) (P : Typ) :
    substTyp (TAbs T t) x P = TAbs (tsubst T x P) (substTyp t (x + 1) (tshift 0 P)) := by
  simp only [substTyp, Nat.add_comm]

@[simp] theorem substTyp_tapp (t : Term) (T : Typ) (x : Nat) (P : Typ) :
    substTyp (TApp t T) x P = TApp (substTyp t x P) (tsubst T x P) := rfl

/-! ## Promotion and inversion of subtyping -/

theorem Promote.sub {e : Env} {S R : Typ} (h : Promote e S R) : Sub e S R := by
  induction h with
  | tvar hb _ ih => exact Sub.tvar hb ih
  | other _ he hwf => exact Sub.reflex he hwf

theorem Sub.arr_inv {e : Env} {S T1 T2 : Typ} (h : Sub e S (Arr T1 T2)) :
    ∃ A B, Promote e S (Arr A B) ∧ Sub e T1 A ∧ Sub e B T2 := by
  generalize hT : Arr T1 T2 = T at h
  induction h with
  | top => cases hT
  | refl => cases hT
  | tvar hb _ ih =>
    obtain ⟨A, B, hp, h1, h2⟩ := ih hT
    exact ⟨A, B, Promote.tvar hb hp, h1, h2⟩
  | arr h1 h2 =>
    cases hT
    have hwf := (Sub.arr h1 h2).wf
    exact ⟨_, _, Promote.other (fun _ => by simp) hwf.1 hwf.2.1, h1, h2⟩
  | all => cases hT

theorem Sub.all_inv {e : Env} {S T1 T2 : Typ} (h : Sub e S (All T1 T2)) :
    ∃ A B, Promote e S (All A B) ∧ Sub e T1 A ∧ Sub (EBound e T1) B T2 := by
  generalize hT : All T1 T2 = T at h
  induction h with
  | top => cases hT
  | refl => cases hT
  | tvar hb _ ih =>
    obtain ⟨A, B, hp, h1, h2⟩ := ih hT
    exact ⟨A, B, Promote.tvar hb hp, h1, h2⟩
  | arr => cases hT
  | all h1 h2 =>
    cases hT
    have hwf := (Sub.all h1 h2).wf
    exact ⟨_, _, Promote.other (fun _ => by simp) hwf.1 hwf.2.1, h1, h2⟩

theorem Typed.app_sub {e : Env} {a b : Term} {A B T11 T12 : Typ} (ha : Typed e a A)
    (hA : Sub e A (Arr T11 T12)) (hb : Typed e b B) (hB : Sub e B T11) :
    ∃ R, Typed e (App a b) R ∧ Sub e R T12 := by
  obtain ⟨X, Y, hp, h1, h2⟩ := hA.arr_inv
  exact ⟨Y, Typed.app ha hp hb (hB.trans h1), h2⟩

/-! ## Type substitution -/

/-- `e` is `e'` with the type binding at depth `k` removed and `P` (a subtype of its bound, `P`
written in `e`) substituted for it in the bindings above. -/
inductive SubstB : Nat → Typ → Env → Env → Prop where
  | here {e : Env} {P Q : Typ} : Sub e P Q → SubstB 0 P (EBound e Q) e
  | var {k : Nat} {P : Typ} {e' e : Env} (T : Typ) :
      SubstB k P e' e → SubstB k P (EVar e' T) (EVar e (tsubst T k P))
  | bound {k : Nat} {P : Typ} {e' e : Env} (T : Typ) :
      SubstB k P e' e → SubstB (k + 1) (tshift 0 P) (EBound e' T) (EBound e (tsubst T k P))

theorem SubstB.nb_eq {k : Nat} {P : Typ} {e' e : Env} (h : SubstB k P e' e) :
    nb e' = nb e + 1 ∧ k ≤ nb e := by
  induction h with
  | here => exact ⟨rfl, Nat.zero_le _⟩
  | var _ _ ih => exact ih
  | bound _ _ ih => simp only [nb]; omega

theorem SubstB.wfP {k : Nat} {P : Typ} {e' e : Env} (h : SubstB k P e' e) : wfTyp e P = true := by
  induction h with
  | here hs => exact hs.wf.2.1
  | var _ _ ih => rw [wfTyp_evar]; exact ih
  | bound _ _ ih =>
    rw [wfTyp_eq] at ih ⊢
    exact tcl_tshift ih (Nat.zero_le _)

theorem SubstB.wfTyp {k : Nat} {P : Typ} {e' e : Env} (h : SubstB k P e' e) {T : Typ}
    (hT : wfTyp e' T = true) : wfTyp e (tsubst T k P) = true := by
  have hn := h.nb_eq
  have hP := h.wfP
  rw [wfTyp_eq] at hT hP ⊢
  rw [hn.1] at hT
  exact tcl_tsubst hT hn.2 hP

theorem SubstB.wfEnv_of {k : Nat} {P : Typ} {e' e : Env} (h : SubstB k P e' e)
    (he : wfEnv e' = true) : wfEnv e = true := by
  induction h with
  | here => simp only [wfEnv_ebound, Bool.and_eq_true] at he; exact he.2
  | var T h ih =>
    simp only [wfEnv_evar, Bool.and_eq_true] at he ⊢
    exact ⟨h.wfTyp he.1, ih he.2⟩
  | bound T h ih =>
    simp only [wfEnv_ebound, Bool.and_eq_true] at he ⊢
    exact ⟨h.wfTyp he.1, ih he.2⟩

theorem tsubst_tshift_zero (U : Typ) (k : Nat) (P : Typ) :
    tsubst (tshift 0 U) (k + 1) (tshift 0 P) = tshift 0 (tsubst U k P) :=
  (tshift_tsubst_le U P (Nat.zero_le k)).symm

theorem SubstB.getVar {k : Nat} {P : Typ} {e' e : Env} (h : SubstB k P e' e) (x : Nat) :
    getVar e x = (getVar e' x).map (fun U => tsubst U k P) := by
  induction h generalizing x with
  | here =>
    simp only [getVar_ebound, Option.map_map]
    rw [show ((fun U => tsubst U 0 _) ∘ tshift 0) = id from funext fun U => tsubst_tshift_cancel U 0 _]
    simp
  | var T _ ih =>
    cases x with
    | zero => rfl
    | succ x => exact ih x
  | @bound k P e' e T _ ih =>
    simp only [getVar_ebound, ih x, Option.map_map]
    congr 1
    funext U
    simp only [Function.comp, tsubst_tshift_zero]

theorem SubstB.getBound_ne {k : Nat} {P : Typ} {e' e : Env} (h : SubstB k P e' e) {x : Nat}
    (hx : x ≠ k) : ∃ y, tsubst (TVar x) k P = TVar y ∧
      getBound e y = (getBound e' x).map (fun U => tsubst U k P) := by
  induction h generalizing x with
  | here =>
    obtain ⟨x, rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    refine ⟨x, by simp [tsubst_tvar], ?_⟩
    simp only [getBound_ebound_succ, Option.map_map]
    rw [show ((fun U => tsubst U 0 _) ∘ tshift 0) = id from funext fun U => tsubst_tshift_cancel U 0 _]
    simp
  | var T _ ih => exact ih hx
  | @bound k P e' e T _ ih =>
    cases x with
    | zero =>
      refine ⟨0, by simp [tsubst_tvar], ?_⟩
      simp only [getBound_ebound_zero, Option.map_some, tsubst_tshift_zero]
    | succ x =>
      obtain ⟨y, hy, hb⟩ := ih (by omega : x ≠ k)
      refine ⟨y + 1, ?_, ?_⟩
      · rw [tsubst_tvar] at hy ⊢
        have hxk : x ≠ k := by omega
        by_cases h1 : x < k
        · rw [ite_eq_left h1] at hy
          cases hy
          rw [ite_eq_left (by omega : x + 1 < k + 1)]
        · rw [ite_eq_right h1, ite_eq_right hxk] at hy
          cases hy
          rw [ite_eq_right (by omega : ¬ x + 1 < k + 1), ite_eq_right (by omega : ¬ x + 1 = k + 1)]
          congr 1; omega
      · simp only [getBound_ebound_succ, hb, Option.map_map]
        congr 1
        funext U
        simp only [Function.comp, tsubst_tshift_zero]

theorem SubstB.getBound_eq {k : Nat} {P : Typ} {e' e : Env} (h : SubstB k P e' e)
    (he : wfEnv e' = true) : ∃ Q', getBound e' k = some Q' ∧ Sub e P (tsubst Q' k P) := by
  induction h with
  | @here e P Q hs => exact ⟨tshift 0 Q, rfl, by rw [tsubst_tshift_cancel]; exact hs⟩
  | var T h ih =>
    simp only [wfEnv_evar, Bool.and_eq_true] at he
    obtain ⟨Q', h1, hs⟩ := ih he.2
    exact ⟨Q', h1, hs.weakenV (InsV.here (h.wfTyp he.1))⟩
  | @bound k P e' e T h ih =>
    simp only [wfEnv_ebound, Bool.and_eq_true] at he
    obtain ⟨Q', h1, hs⟩ := ih he.2
    refine ⟨tshift 0 Q', by simp only [getBound_ebound_succ, h1, Option.map_some], ?_⟩
    rw [tsubst_tshift_zero]
    exact hs.weakenB (InsB.here (h.wfTyp he.1))

theorem Sub.substB {e' : Env} {S T : Typ} (h : Sub e' S T) :
    ∀ {k : Nat} {P : Typ} {e : Env}, SubstB k P e' e → Sub e (tsubst S k P) (tsubst T k P) := by
  induction h with
  | top he hS => intro k P e hs; exact Sub.top (hs.wfEnv_of he) (hs.wfTyp hS)
  | @refl e' x he hx =>
    intro k P e hs
    by_cases hxk : x = k
    · subst hxk
      simp only [tsubst_tvar, Nat.lt_irrefl, ite_false, ite_true]
      exact Sub.reflex (hs.wfEnv_of he) hs.wfP
    · obtain ⟨y, hy, _⟩ := hs.getBound_ne hxk
      have := hs.wfTyp hx
      rw [hy] at this ⊢
      exact Sub.refl (hs.wfEnv_of he) this
  | @tvar e' x U T hb hsub ih =>
    intro k P e hs
    by_cases hxk : x = k
    · subst hxk
      obtain ⟨Q', h1, hPQ⟩ := hs.getBound_eq hsub.wf.1
      rw [hb] at h1
      cases h1
      simp only [tsubst_tvar, Nat.lt_irrefl, ite_false, ite_true]
      exact hPQ.trans (ih hs)
    · obtain ⟨y, hy, hb'⟩ := hs.getBound_ne hxk
      rw [hy]
      exact Sub.tvar (by rw [hb', hb]; rfl) (ih hs)
  | arr _ _ ih1 ih2 => intro k P e hs; exact Sub.arr (ih1 hs) (ih2 hs)
  | all _ _ ih1 ih2 =>
    intro k P e hs
    simp only [tsubst_all]
    exact Sub.all (ih1 hs) (ih2 (SubstB.bound _ hs))

theorem Sub.subst0 {e : Env} {Q S T P : Typ} (h : Sub (EBound e Q) S T) (hPQ : Sub e P Q) :
    Sub e (tsubst S 0 P) (tsubst T 0 P) :=
  h.substB (SubstB.here hPQ)

theorem Typed.tapp_sub {e : Env} {a : Term} {A T11 T12 P : Typ} (ha : Typed e a A)
    (hA : Sub e A (All T11 T12)) (hP : Sub e P T11) :
    ∃ R, Typed e (TApp a P) R ∧ Sub e R (tsubst T12 0 P) := by
  obtain ⟨X, Y, hp, h1, h2⟩ := hA.all_inv
  exact ⟨tsubst Y 0 P, Typed.tapp ha hp (hP.trans h1), h2.subst0 hP⟩

/-- Removing a term binding from the result of a typing in an extended environment. -/
theorem Sub.strengthen0 {e : Env} {U S T : Typ} (h : Sub (EVar e U) S T) (hU : wfTyp e U = true) :
    Sub e S T :=
  h.strengthen (InsV.here hU)

theorem Typed.substB {e' : Env} {t : Term} {T : Typ} (h : Typed e' t T) :
    ∀ {k : Nat} {P : Typ} {e : Env}, SubstB k P e' e →
      ∃ R, Typed e (substTyp t k P) R ∧ Sub e R (tsubst T k P) := by
  induction h with
  | @var e' x T he hx =>
    intro k P e hs
    have hT : Typed e (Var x) (tsubst T k P) :=
      Typed.var (hs.wfEnv_of he) (by rw [hs.getVar, hx]; rfl)
    exact ⟨_, hT, Sub.reflex hT.wf.1 hT.wf.2⟩
  | @abs e' T1 T2 t _ ih =>
    intro k P e hs
    obtain ⟨R, hR, hsub⟩ := ih (SubstB.var T1 hs)
    have hwf := hR.wf.1
    simp only [wfEnv_evar, Bool.and_eq_true] at hwf
    refine ⟨Arr (tsubst T1 k P) R, Typed.abs hR, ?_⟩
    exact Sub.arr (Sub.reflex hwf.2 hwf.1) (hsub.strengthen0 hwf.1)
  | app _ hp _ hs2 ih1 ih2 =>
    intro k P e hs
    obtain ⟨A, hA, hsA⟩ := ih1 hs
    obtain ⟨B, hB, hsB⟩ := ih2 hs
    have h1 := hp.sub.substB hs
    exact Typed.app_sub hA (hsA.trans h1) hB (hsB.trans (hs2.substB hs))
  | @tabs e' T1 T2 t _ ih =>
    intro k P e hs
    obtain ⟨R, hR, hsub⟩ := ih (SubstB.bound T1 hs)
    have hwf := hR.wf.1
    simp only [wfEnv_ebound, Bool.and_eq_true] at hwf
    refine ⟨All (tsubst T1 k P) R, by rw [substTyp_tabs]; exact Typed.tabs hR, ?_⟩
    simp only [tsubst_all]
    exact Sub.all (Sub.reflex hwf.2 hwf.1) hsub
  | @tapp e' t1 T1 T11 T12 T2 _ hp hs2 ih =>
    intro k P e hs
    obtain ⟨A, hA, hsA⟩ := ih hs
    have h1 := hp.sub.substB hs
    simp only [tsubst_all] at h1
    obtain ⟨R, hR, hsR⟩ := Typed.tapp_sub hA (hsA.trans h1) (hs2.substB hs)
    refine ⟨R, hR, ?_⟩
    rw [tsubst_tsubst T12 T2 P (Nat.zero_le k)]
    exact hsR

/-! ## Term substitution -/

theorem Typed.weakenV0 {e : Env} {t : Term} {T U : Typ} (h : Typed e t T) (hU : wfTyp e U = true) :
    Typed (EVar e U) (shift 0 t) T := by
  have := h.weakenV (InsV.here hU) (k := 0)
  simpa using this

theorem Typed.substV {e' : Env} {t : Term} {T : Typ} (h : Typed e' t T) :
    ∀ {k : Nat} {e : Env} {s : Term} {S U : Typ}, InsV k e e' → getVar e' k = some U →
      Typed e s S → Sub e S U → ∃ R, Typed e (subst t k s) R ∧ Sub e R T := by
  induction h with
  | @var e' x T he hx =>
    intro k e s S U hi hk hts hSU
    have he' := hi.wfEnv_iff.1 he
    rw [subst_var]
    split
    · rename_i hlt
      have hT : Typed e (Var x) T := Typed.var he' (by rw [← hi.getVar_lt hlt]; exact hx)
      exact ⟨T, hT, Sub.reflex he' hT.wf.2⟩
    · split
      · rename_i hxk
        subst hxk
        rw [hk] at hx
        cases hx
        exact ⟨S, hts, hSU⟩
      · rename_i hge hne
        obtain ⟨x, rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
        have hT : Typed e (Var x) T :=
          Typed.var he' (by rw [← hi.getVar_ge (by omega : k ≤ x)]; exact hx)
        exact ⟨T, by simpa using hT, Sub.reflex he' hT.wf.2⟩
  | @abs e' T1 T2 t ht ih =>
    intro k e s S U hi hk hts hSU
    have hwf := ht.wf.1
    simp only [wfEnv_evar, Bool.and_eq_true] at hwf
    have hT1 : wfTyp e T1 = true := by rw [← hi.wfTyp_eq]; exact hwf.1
    obtain ⟨R, hR, hsub⟩ :=
      ih (InsV.var T1 hi) (by simpa using hk) (hts.weakenV0 hT1) (hSU.weakenV (InsV.here hT1))
    refine ⟨Arr T1 R, by rw [subst_abs]; exact Typed.abs hR, ?_⟩
    exact Sub.arr (Sub.reflex hts.wf.1 hT1) (hsub.strengthen0 hT1)
  | app _ hp _ hs2 ih1 ih2 =>
    intro k e s S U hi hk hts hSU
    obtain ⟨A, hA, hsA⟩ := ih1 hi hk hts hSU
    obtain ⟨B, hB, hsB⟩ := ih2 hi hk hts hSU
    exact Typed.app_sub hA (hsA.trans (hp.sub.strengthen hi)) hB (hsB.trans (hs2.strengthen hi))
  | @tabs e' T1 T2 t ht ih =>
    intro k e s S U hi hk hts hSU
    have hwf := ht.wf.1
    simp only [wfEnv_ebound, Bool.and_eq_true] at hwf
    have hT1 : wfTyp e T1 = true := by rw [← hi.wfTyp_eq]; exact hwf.1
    have hs' := hts.weakenB (InsB.here hT1) (k := 0)
    obtain ⟨R, hR, hsub⟩ :=
      ih (InsV.bound T1 hi) (by simp only [getVar_ebound, hk, Option.map_some]) hs'
        (hSU.weakenB (InsB.here hT1))
    refine ⟨All T1 R, Typed.tabs hR, ?_⟩
    exact Sub.all (Sub.reflex hts.wf.1 hT1) hsub
  | tapp _ hp hs2 ih =>
    intro k e s S U hi hk hts hSU
    obtain ⟨A, hA, hsA⟩ := ih hi hk hts hSU
    exact Typed.tapp_sub hA (hsA.trans (hp.sub.strengthen hi)) (hs2.strengthen hi)

/-- Substitution for the innermost term variable. -/
theorem Typed.subst0 {e : Env} {t s : Term} {T U S : Typ} (ht : Typed (EVar e U) t T)
    (hs : Typed e s S) (hSU : Sub e S U) : ∃ R, Typed e (subst t 0 s) R ∧ Sub e R T :=
  ht.substV (InsV.here hSU.wf.2.2) rfl hs hSU

/-- Substitution for the innermost type variable. -/
theorem Typed.substB0 {e : Env} {t : Term} {T Q P : Typ} (ht : Typed (EBound e Q) t T)
    (hPQ : Sub e P Q) : ∃ R, Typed e (substTyp t 0 P) R ∧ Sub e R (tsubst T 0 P) :=
  ht.substB (SubstB.here hPQ)

end SystemF.Lib
