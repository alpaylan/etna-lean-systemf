import EtnaLean.SystemF.Lib.Shift
/-!
# System F: reflexivity, transitivity and narrowing of `Sub`

POPLmark 1A for the algorithmic full F<: rules of `Sub`: transitivity at a middle type `Q` and
narrowing of a bound `Q` (to a subtype `P`) are proved together by strong induction on the size of
`Q` (`trans_narrow`). Narrowing at `Q` uses transitivity at a shift of `Q` (same size), and
transitivity at `All Q1 Q2` uses narrowing at `Q1` and transitivity at `Q1` and `Q2`.
-/

namespace SystemF.Lib
open SystemF Typ Term Env SystemF.Impl

theorem Sub.reflex {e : Env} {T : Typ} (he : wfEnv e = true) (hT : wfTyp e T = true) : Sub e T T := by
  induction T generalizing e with
  | Top => exact Sub.top he rfl
  | TVar x => exact Sub.refl he hT
  | Arr a b iha ihb =>
    simp only [wfTyp, Bool.and_eq_true] at hT
    exact Sub.arr (iha he hT.1) (ihb he hT.2)
  | All a b iha ihb =>
    simp only [wfTyp, Bool.and_eq_true] at hT
    exact Sub.all (iha he hT.1) (ihb (by simp only [wfEnv_ebound, hT.1, he, Bool.and_self]) hT.2)

/-- `e2` is `e1` with the bound `Q` of the type variable at depth `k` replaced by a subtype. -/
inductive NarrowB (Q : Typ) : Nat → Env → Env → Prop where
  | here {e : Env} {P : Typ} : Sub e P Q → NarrowB Q 0 (EBound e Q) (EBound e P)
  | var {k : Nat} {e1 e2 : Env} (T : Typ) : NarrowB Q k e1 e2 → NarrowB Q k (EVar e1 T) (EVar e2 T)
  | bound {k : Nat} {e1 e2 : Env} (T : Typ) :
      NarrowB Q k e1 e2 → NarrowB Q (k + 1) (EBound e1 T) (EBound e2 T)

theorem NarrowB.nb_eq {Q : Typ} {k : Nat} {e1 e2 : Env} (h : NarrowB Q k e1 e2) : nb e2 = nb e1 := by
  induction h with
  | here => rfl
  | var _ _ ih => exact ih
  | bound _ _ ih => simp only [nb, ih]

theorem NarrowB.wfTyp_eq {Q : Typ} {k : Nat} {e1 e2 : Env} (h : NarrowB Q k e1 e2) (T : Typ) :
    wfTyp e2 T = wfTyp e1 T := by
  rw [SystemF.Lib.wfTyp_eq, SystemF.Lib.wfTyp_eq, h.nb_eq]

theorem NarrowB.wfEnv_of {Q : Typ} {k : Nat} {e1 e2 : Env} (h : NarrowB Q k e1 e2)
    (he : wfEnv e1 = true) : wfEnv e2 = true := by
  induction h with
  | here hs =>
    simp only [wfEnv_ebound, Bool.and_eq_true] at he ⊢
    exact ⟨hs.wf.2.1, he.2⟩
  | var T h ih =>
    simp only [wfEnv_evar, Bool.and_eq_true] at he ⊢
    exact ⟨by rw [h.wfTyp_eq]; exact he.1, ih he.2⟩
  | bound T h ih =>
    simp only [wfEnv_ebound, Bool.and_eq_true] at he ⊢
    exact ⟨by rw [h.wfTyp_eq]; exact he.1, ih he.2⟩

theorem NarrowB.getBound_ne {Q : Typ} {k : Nat} {e1 e2 : Env} (h : NarrowB Q k e1 e2) {x : Nat}
    (hx : x ≠ k) : getBound e2 x = getBound e1 x := by
  induction h generalizing x with
  | here =>
    obtain ⟨x, rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    simp only [getBound_ebound_succ]
  | var _ _ ih => exact ih hx
  | bound _ _ ih =>
    cases x with
    | zero => rfl
    | succ x => simp only [getBound_ebound_succ, ih (by omega : x ≠ _)]

theorem NarrowB.getBound_eq {Q : Typ} {k : Nat} {e1 e2 : Env} (h : NarrowB Q k e1 e2)
    (he : wfEnv e1 = true) :
    ∃ P' Q', getBound e1 k = some Q' ∧ getBound e2 k = some P' ∧ Sub e2 P' Q' ∧
      tsize Q' = tsize Q := by
  induction h with
  | @here e P hs =>
    refine ⟨tshift 0 P, tshift 0 Q, rfl, rfl, hs.weakenB (InsB.here hs.wf.2.1), tsize_tshift _ _⟩
  | var T h ih =>
    simp only [wfEnv_evar, Bool.and_eq_true] at he
    obtain ⟨P', Q', h1, h2, hs, hsz⟩ := ih he.2
    exact ⟨P', Q', h1, h2, hs.weakenV (InsV.here (by rw [h.wfTyp_eq]; exact he.1)), hsz⟩
  | bound T h ih =>
    simp only [wfEnv_ebound, Bool.and_eq_true] at he
    obtain ⟨P', Q', h1, h2, hs, hsz⟩ := ih he.2
    refine ⟨tshift 0 P', tshift 0 Q', ?_, ?_, ?_, ?_⟩
    · simp only [getBound_ebound_succ, h1, Option.map_some]
    · simp only [getBound_ebound_succ, h2, Option.map_some]
    · exact hs.weakenB (InsB.here (by rw [h.wfTyp_eq]; exact he.1))
    · rw [tsize_tshift]; exact hsz

/-- Transitivity at middle types of size at most `n`. -/
def TransAt (n : Nat) : Prop :=
  ∀ ⦃e : Env⦄ ⦃S Q T : Typ⦄, tsize Q ≤ n → Sub e S Q → Sub e Q T → Sub e S T

/-- Narrowing of bounds of size at most `n`. -/
def NarrowAt (n : Nat) : Prop :=
  ∀ ⦃Q : Typ⦄ ⦃k : Nat⦄ ⦃e1 e2 : Env⦄ ⦃M N : Typ⦄,
    tsize Q ≤ n → NarrowB Q k e1 e2 → Sub e1 M N → Sub e2 M N

theorem narrowAt_of_transAt {n : Nat} (ht : TransAt n) : NarrowAt n := by
  intro Q k e1 e2 M N hQ hn hs
  induction hs generalizing k e2 with
  | top he hS => exact Sub.top (hn.wfEnv_of he) (by rw [hn.wfTyp_eq]; exact hS)
  | refl he hx => exact Sub.refl (hn.wfEnv_of he) (by rw [hn.wfTyp_eq]; exact hx)
  | @tvar e x U T hb hs ih =>
    by_cases hx : x = k
    · subst hx
      obtain ⟨P', Q', h1, h2, hPQ, hsz⟩ := hn.getBound_eq hs.wf.1
      rw [hb] at h1
      cases h1
      exact Sub.tvar h2 (ht (by omega) hPQ (ih hn))
    · exact Sub.tvar (by rw [hn.getBound_ne hx]; exact hb) (ih hn)
  | arr _ _ ih1 ih2 => exact Sub.arr (ih1 hn) (ih2 hn)
  | all _ _ ih1 ih2 => exact Sub.all (ih1 hn) (ih2 (NarrowB.bound _ hn))

theorem transAt_of_lt {n : Nat} (ih : ∀ m, m < n → TransAt m ∧ NarrowAt m) : TransAt n := by
  intro e S Q T hQ h1 h2
  induction h1 generalizing T with
  | top he hS =>
    cases h2 with
    | top _ _ => exact Sub.top he hS
  | refl _ _ => exact h2
  | tvar hb _ ihU => exact Sub.tvar hb (ihU hQ h2)
  | @arr e S1 S2 Q1 Q2 hq1 hq2 _ _ =>
    have hwf := (Sub.arr hq1 hq2).wf
    cases h2 with
    | top _ _ => exact Sub.top hwf.1 hwf.2.1
    | arr hT1 hT2 =>
      simp only [tsize] at hQ
      exact Sub.arr ((ih _ (by omega : tsize Q1 < n)).1 (Nat.le_refl _) hT1 hq1)
        ((ih _ (by omega : tsize Q2 < n)).1 (Nat.le_refl _) hq2 hT2)
  | @all e S1 S2 Q1 Q2 hq1 hq2 _ _ =>
    have hwf := (Sub.all hq1 hq2).wf
    cases h2 with
    | top _ _ => exact Sub.top hwf.1 hwf.2.1
    | all hT1 hT2 =>
      simp only [tsize] at hQ
      have h1' := (ih _ (by omega : tsize Q1 < n)).1 (Nat.le_refl _) hT1 hq1
      have hq2' := (ih _ (by omega : tsize Q1 < n)).2 (Nat.le_refl _) (NarrowB.here hT1) hq2
      exact Sub.all h1' ((ih _ (by omega : tsize Q2 < n)).1 (Nat.le_refl _) hq2' hT2)

theorem trans_narrow (n : Nat) : TransAt n ∧ NarrowAt n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have ht := transAt_of_lt ih
    exact ⟨ht, narrowAt_of_transAt ht⟩

theorem Sub.trans {e : Env} {S Q T : Typ} (h1 : Sub e S Q) (h2 : Sub e Q T) : Sub e S T :=
  (trans_narrow (tsize Q)).1 (Nat.le_refl _) h1 h2

theorem Sub.narrow {e : Env} {P Q M N : Typ} (hs : Sub (EBound e Q) M N) (hPQ : Sub e P Q) :
    Sub (EBound e P) M N :=
  (trans_narrow (tsize Q)).2 (Nat.le_refl _) (NarrowB.here hPQ) hs

end SystemF.Lib
