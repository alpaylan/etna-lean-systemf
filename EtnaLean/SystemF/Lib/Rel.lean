import EtnaLean.SystemF.Lib.Env
/-!
# System F: fuel-free relations for the type checker

`Sub`, `Promote` and `Typed` have one rule per clause of `subCheck`, `promoteTVar` and `getTyp`
(`Sub` is POPLmark 1A's algorithmic subtyping for full F<:; its `tvar` rule has no side condition,
unlike `subCheck`'s third clause, which is tried after the `Top` and reflexivity clauses, but it
derives nothing more). Soundness: a fuelled success gives the relation (`sub_of_subCheck`,
`promote_of_promoteTVar`, `typed_of_getTyp`). Completeness: the relation gives success at every
large enough fuel (`subCheck_of_sub`, `promoteTVar_of_promote`, `getTyp_of_typed`). The
metatheory is done on the relations.
-/

namespace SystemF.Lib
open SystemF Typ Term Env SystemF.Impl

/-- Subtyping `S <: T` in `e` (POPLmark 1A, algorithmic full F<:). -/
inductive Sub : Env → Typ → Typ → Prop where
  | top {e : Env} {S : Typ} : wfEnv e = true → wfTyp e S = true → Sub e S Top
  | refl {e : Env} {x : Nat} : wfEnv e = true → wfTyp e (TVar x) = true → Sub e (TVar x) (TVar x)
  | tvar {e : Env} {x : Nat} {U T : Typ} : getBound e x = some U → Sub e U T → Sub e (TVar x) T
  | arr {e : Env} {S1 S2 T1 T2 : Typ} : Sub e T1 S1 → Sub e S2 T2 → Sub e (Arr S1 S2) (Arr T1 T2)
  | all {e : Env} {S1 S2 T1 T2 : Typ} :
      Sub e T1 S1 → Sub (EBound e T1) S2 T2 → Sub e (All S1 S2) (All T1 T2)

/-- `promoteTVar` without fuel: follow type-variable bounds to a non-variable type. -/
inductive Promote : Env → Typ → Typ → Prop where
  | tvar {e : Env} {x : Nat} {U T : Typ} : getBound e x = some U → Promote e U T → Promote e (TVar x) T
  | other {e : Env} {S : Typ} : (∀ x, S ≠ TVar x) → wfEnv e = true → wfTyp e S = true → Promote e S S

/-- `getTyp` without fuel. -/
inductive Typed : Env → Term → Typ → Prop where
  | var {e : Env} {x : Nat} {T : Typ} : wfEnv e = true → getVar e x = some T → Typed e (Var x) T
  | abs {e : Env} {T1 T2 : Typ} {t : Term} : Typed (EVar e T1) t T2 → Typed e (Abs T1 t) (Arr T1 T2)
  | app {e : Env} {t1 t2 : Term} {T1 T11 T12 T2 : Typ} :
      Typed e t1 T1 → Promote e T1 (Arr T11 T12) → Typed e t2 T2 → Sub e T2 T11 →
      Typed e (App t1 t2) T12
  | tabs {e : Env} {T1 T2 : Typ} {t : Term} :
      Typed (EBound e T1) t T2 → Typed e (TAbs T1 t) (All T1 T2)
  | tapp {e : Env} {t1 : Term} {T1 T11 T12 T2 : Typ} :
      Typed e t1 T1 → Promote e T1 (All T11 T12) → Sub e T2 T11 →
      Typed e (TApp t1 T2) (tsubst T12 0 T2)

/-! ## Well-formedness of derivations -/

theorem wfTyp_tvar_of_getBound {e : Env} {x : Nat} {U : Typ} (h : getBound e x = some U) :
    wfTyp e (TVar x) = true := by
  have := getBound_isSome e x
  rw [h] at this
  rw [wfTyp_tvar]; exact this.symm

theorem Sub.wf {e : Env} {S T : Typ} (h : Sub e S T) :
    wfEnv e = true ∧ wfTyp e S = true ∧ wfTyp e T = true := by
  induction h with
  | top he hS => exact ⟨he, hS, rfl⟩
  | refl he hx => exact ⟨he, hx, hx⟩
  | tvar hb _ ih => exact ⟨ih.1, wfTyp_tvar_of_getBound hb, ih.2.2⟩
  | arr _ _ ih1 ih2 =>
    simp only [wfTyp, Bool.and_eq_true]
    exact ⟨ih1.1, ⟨ih1.2.2, ih2.2.1⟩, ⟨ih1.2.1, ih2.2.2⟩⟩
  | all _ _ ih1 ih2 =>
    simp only [wfTyp, Bool.and_eq_true]
    refine ⟨ih1.1, ⟨ih1.2.2, ?_⟩, ⟨ih1.2.1, ih2.2.2⟩⟩
    rw [wfTyp_ebound_iff _ _ _]; exact ih2.2.1

theorem Promote.wf {e : Env} {S T : Typ} (h : Promote e S T) :
    wfEnv e = true ∧ wfTyp e S = true ∧ wfTyp e T = true := by
  induction h with
  | tvar hb _ ih => exact ⟨ih.1, wfTyp_tvar_of_getBound hb, ih.2.2⟩
  | other _ he hS => exact ⟨he, hS, hS⟩

theorem Typed.wf {e : Env} {t : Term} {T : Typ} (h : Typed e t T) :
    wfEnv e = true ∧ wfTyp e T = true := by
  induction h with
  | var he hx => exact ⟨he, getVar_wf he hx⟩
  | abs _ ih =>
    simp only [wfEnv_evar, Bool.and_eq_true, wfTyp_evar] at ih
    simp only [wfTyp, Bool.and_eq_true]
    exact ⟨ih.1.2, ih.1.1, ih.2⟩
  | app _ hp _ _ ih1 _ =>
    have := hp.wf.2.2
    simp only [wfTyp, Bool.and_eq_true] at this
    exact ⟨ih1.1, this.2⟩
  | tabs _ ih =>
    simp only [wfEnv_ebound, Bool.and_eq_true] at ih
    simp only [wfTyp, Bool.and_eq_true]
    exact ⟨ih.1.2, ih.1.1, ih.2⟩
  | tapp _ hp hs ih1 =>
    have h1 := hp.wf.2.2
    have h2 := hs.wf.2.1
    simp only [wfTyp, Bool.and_eq_true] at h1
    simp only [wfTyp_eq, nb] at h1 h2 ⊢
    exact ⟨ih1.1, tcl_tsubst h1.2 (Nat.zero_le _) h2⟩

/-! ## Soundness: fuelled success gives the relation -/

theorem sub_of_subCheck {n : Nat} {e : Env} {S T : Typ} (h : subCheck n e S T = true) : Sub e S T := by
  induction n generalizing e S T with
  | zero => simp [subCheck] at h
  | succ n ih =>
    by_cases hT : T = Top
    · subst hT
      rw [subCheck.eq_2] at h
      simp only [Bool.and_eq_true] at h
      exact Sub.top h.1 h.2
    · cases S with
      | Top => cases T <;> simp_all [subCheck]
      | TVar x =>
        rw [subCheck.eq_3 _ _ _ _ hT] at h
        split at h
        · rename_i heq
          subst heq
          simp only [Bool.and_eq_true] at h
          exact Sub.refl h.1 h.2
        · split at h
          · rename_i U hb
            exact Sub.tvar hb (ih h)
          · simp at h
      | Arr s1 s2 =>
        cases T with
        | Arr t1 t2 =>
          rw [subCheck.eq_4] at h
          simp only [Bool.and_eq_true] at h
          exact Sub.arr (ih h.1) (ih h.2)
        | _ => simp_all [subCheck]
      | All s1 s2 =>
        cases T with
        | All t1 t2 =>
          rw [subCheck.eq_5] at h
          simp only [Bool.and_eq_true] at h
          exact Sub.all (ih h.1) (ih h.2)
        | _ => simp_all [subCheck]

theorem promote_of_promoteTVar {n : Nat} {e : Env} {S T : Typ} (h : promoteTVar n e S = some T) :
    Promote e S T := by
  induction n generalizing S T with
  | zero => simp [promoteTVar] at h
  | succ n ih =>
    by_cases hS : ∃ x, S = TVar x
    · obtain ⟨x, rfl⟩ := hS
      rw [promoteTVar.eq_2] at h
      split at h
      · rename_i U hb
        exact Promote.tvar hb (ih h)
      · simp at h
    · have hS' : ∀ x, S ≠ TVar x := fun x hx => hS ⟨x, hx⟩
      rw [promoteTVar.eq_3 _ _ _ (by simp) (fun _ x _ hx => hS' x hx)] at h
      split at h
      · simp at h
      · rename_i hwf
        simp only [Option.some.injEq] at h
        subst h
        have hwf' : (wfEnv e && wfTyp e S) = true := by simpa using hwf
        simp only [Bool.and_eq_true] at hwf'
        exact Promote.other hS' hwf'.1 hwf'.2

theorem typed_of_getTyp {n : Nat} {e : Env} {t : Term} {T : Typ} (h : getTyp n e t = some T) :
    Typed e t T := by
  induction t generalizing e T with
  | Var x =>
    simp only [getTyp] at h
    split at h
    · exact Typed.var (by assumption) h
    · simp at h
  | Abs T1 t ih =>
    simp only [getTyp] at h
    split at h
    · rename_i T2 h2
      simp only [Option.some.injEq] at h
      subst h
      exact Typed.abs (ih h2)
    · simp at h
  | App t1 t2 ih1 ih2 =>
    simp only [getTyp] at h
    split at h
    · simp at h
    · rename_i T1 h1
      split at h
      · rename_i T11 T12 hp
        split at h
        · rename_i T2 h2
          split at h
          · rename_i hs
            simp only [Option.some.injEq] at h
            subst h
            exact Typed.app (ih1 h1) (promote_of_promoteTVar hp) (ih2 h2) (sub_of_subCheck hs)
          · simp at h
        · simp at h
      · simp at h
  | TAbs T1 t ih =>
    simp only [getTyp] at h
    split at h
    · rename_i T2 h2
      simp only [Option.some.injEq] at h
      subst h
      exact Typed.tabs (ih h2)
    · simp at h
  | TApp t1 T2 ih =>
    simp only [getTyp] at h
    split at h
    · rename_i T1 h1
      split at h
      · rename_i T11 T12 hp
        split at h
        · rename_i hs
          simp only [Option.some.injEq] at h
          subst h
          exact Typed.tapp (ih h1) (promote_of_promoteTVar hp) (sub_of_subCheck hs)
        · simp at h
      · simp at h
    · simp at h

/-! ## Completeness: the relation gives success at every large enough fuel -/

theorem subCheck_of_sub {e : Env} {S T : Typ} (h : Sub e S T) :
    ∃ N, ∀ n, N ≤ n → subCheck n e S T = true := by
  induction h with
  | top he hS =>
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [subCheck.eq_2, he, hS]; rfl
  | refl he hx =>
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [subCheck.eq_3 _ _ _ _ (by simp)]
    simp [he, hx]
  | @tvar e x U T hb hs ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hwf := hs.wf
    have hx := wfTyp_tvar_of_getBound hb
    by_cases hT : T = Top
    · subst hT
      rw [subCheck.eq_2, hwf.1, hx]; rfl
    · rw [subCheck.eq_3 _ _ _ _ hT]
      split
      · rw [hwf.1, hx]; rfl
      · rw [hb]; exact hN m (by omega)
  | arr _ _ ih1 ih2 =>
    obtain ⟨N1, h1⟩ := ih1
    obtain ⟨N2, h2⟩ := ih2
    refine ⟨max N1 N2 + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [subCheck.eq_4, h1 m (by omega), h2 m (by omega)]; rfl
  | all _ _ ih1 ih2 =>
    obtain ⟨N1, h1⟩ := ih1
    obtain ⟨N2, h2⟩ := ih2
    refine ⟨max N1 N2 + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [subCheck.eq_5, h1 m (by omega), h2 m (by omega)]; rfl

theorem promoteTVar_of_promote {e : Env} {S T : Typ} (h : Promote e S T) :
    ∃ N, ∀ n, N ≤ n → promoteTVar n e S = some T := by
  induction h with
  | tvar hb _ ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [promoteTVar.eq_2, hb]
    exact hN m (by omega)
  | other hS he hwf =>
    refine ⟨1, fun n hn => ?_⟩
    rw [promoteTVar.eq_3 _ _ _ (by omega) (fun _ x _ hx => hS x hx), he, hwf]; rfl

theorem getTyp_of_typed {e : Env} {t : Term} {T : Typ} (h : Typed e t T) :
    ∃ N, ∀ n, N ≤ n → getTyp n e t = some T := by
  induction h with
  | var he hx => exact ⟨0, fun n _ => by simp only [getTyp, he, ite_true, hx]⟩
  | abs _ ih =>
    obtain ⟨N, hN⟩ := ih
    exact ⟨N, fun n hn => by simp only [getTyp, hN n hn]⟩
  | app _ _ _ _ ih1 ih2 =>
    rename_i hp _ hs
    obtain ⟨N1, h1⟩ := ih1
    obtain ⟨N2, h2⟩ := ih2
    obtain ⟨N3, h3⟩ := promoteTVar_of_promote hp
    obtain ⟨N4, h4⟩ := subCheck_of_sub hs
    refine ⟨max (max N1 N2) (max N3 N4), fun n hn => ?_⟩
    simp only [getTyp, h1 n (by omega), h2 n (by omega), h3 n (by omega), h4 n (by omega), ite_true]
  | tabs _ ih =>
    obtain ⟨N, hN⟩ := ih
    exact ⟨N, fun n hn => by simp only [getTyp, hN n hn]⟩
  | tapp _ hp hs ih =>
    obtain ⟨N1, h1⟩ := ih
    obtain ⟨N3, h3⟩ := promoteTVar_of_promote hp
    obtain ⟨N4, h4⟩ := subCheck_of_sub hs
    refine ⟨max N1 (max N3 N4), fun n hn => ?_⟩
    simp only [getTyp, h1 n (by omega), h3 n (by omega), h4 n (by omega), ite_true]

end SystemF.Lib
