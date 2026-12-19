import EtnaLean.SystemF.Claims.subst_var_no_decr.Scope
import EtnaLean.SystemF.Claims.subst_var_no_decr.Bridge
/-!
# SystemF/subst_var_no_decr: where the buggy step agrees with the base step

`redexBodiesClosed t` (pure input condition, no reduction): the body `b` of every β-redex
`App (Abs _ b) a` of `t` refers only to its own λ and to binders inside it (`hasFree 1 b = false`).
Under it the buggy `pstep` is the base `pstep` (`pstep_eq_of_redexBodiesClosed`): such a body
stays closed under `pstep` (`sbRed_closed`), and on a body with no occurrence past the substituted
index the buggy and the base `subst` agree (`subst_eq_of_closed`); `Impl.subst` keeps a term
closed (`implSubst_closed`).
-/

namespace SystemF.Claims.subst_var_no_decr
open SystemF Typ Term Env

/-- `t` is a β-redex function whose body points past the redex's own λ. -/
def redexOK : Term → Bool
  | Abs _ b => !hasFree 1 b
  | _ => true

/-- Every β-redex `App (Abs _ b) a` of `t` has `hasFree 1 b = false`. -/
def redexBodiesClosed : Term → Bool
  | Var _ => true
  | Abs _ b => redexBodiesClosed b
  | App a c => redexOK a && redexBodiesClosed a && redexBodiesClosed c
  | TAbs _ b => redexBodiesClosed b
  | TApp a _ => redexBodiesClosed a

/-- Below the substituted index the mutant's `subst` is the base `subst`. -/
theorem subst_eq_of_closed (u s : Term) (x : Nat) (h : hasFree (x + 1) u = false) :
    Sb_subst_var_no_decr.subst u x s = Impl.subst u x s := by
  induction u generalizing x s with
  | Var y =>
    simp only [hasFree, decide_eq_false_iff_not, Nat.not_le] at h
    simp only [Sb_subst_var_no_decr.subst, Impl.subst]
    by_cases hy : y < x
    · simp only [hy, ↓reduceIte]
    · simp only [show y = x by omega, ↓reduceIte]
  | Abs T b ih =>
    simp only [hasFree] at h
    simp only [Sb_subst_var_no_decr.subst, Impl.subst, shift_eq]
    rw [ih _ _ (by rw [show 1 + x + 1 = x + 1 + 1 by omega]; exact h)]
  | App a c iha ihc =>
    simp only [hasFree, Bool.or_eq_false_iff] at h
    simp only [Sb_subst_var_no_decr.subst, Impl.subst, iha _ _ h.1, ihc _ _ h.2]
  | TAbs T b ih =>
    simp only [hasFree] at h
    simp only [Sb_subst_var_no_decr.subst, Impl.subst, shiftTyp_eq, ih _ _ h]
  | TApp a T ih =>
    simp only [hasFree] at h
    simp only [Sb_subst_var_no_decr.subst, Impl.subst, ih _ _ h]

/-- The base `subst` keeps a term closed. -/
theorem implSubst_closed (u s : Term) (x j : Nat) (hxj : x ≤ j) (hu : hasFree (j + 1) u = false)
    (hs : hasFree j s = false) : hasFree j (Impl.subst u x s) = false := by
  induction u generalizing x j s with
  | Var y =>
    simp only [hasFree, decide_eq_false_iff_not, Nat.not_le] at hu
    simp only [Impl.subst]
    split
    · simp only [hasFree, decide_eq_false_iff_not, Nat.not_le]; omega
    · split
      · exact hs
      · simp only [hasFree, decide_eq_false_iff_not, Nat.not_le]; omega
  | Abs T b ih =>
    simp only [hasFree] at hu
    simp only [Impl.subst, hasFree]
    exact ih _ _ _ (by omega) hu (by rw [← shift_eq, hasFree_shift_zero]; exact hs)
  | App a c iha ihc =>
    simp only [hasFree, Bool.or_eq_false_iff] at hu
    simp only [Impl.subst, hasFree, iha _ _ _ hxj hu.1 hs, ihc _ _ _ hxj hu.2 hs, Bool.or_self]
  | TAbs T b ih =>
    simp only [hasFree] at hu
    simp only [Impl.subst, hasFree]
    exact ih _ _ _ hxj hu (by rw [← shiftTyp_eq, hasFree_shiftTyp]; exact hs)
  | TApp a T ih =>
    simp only [hasFree] at hu
    simp only [Impl.subst, hasFree]
    exact ih _ _ _ hxj hu hs

/-- Under `redexBodiesClosed`, the buggy step is the base step, and the buggy reduct of a closed
term is closed. -/
theorem pstep_eq_of_redexBodiesClosed (t : Term) (hr : redexBodiesClosed t = true) :
    Sb_subst_var_no_decr.pstep t = Impl.pstep t ∧
      ∀ j, hasFree j t = false → hasFree j (sbRed t) = false := by
  induction t using Sb_subst_var_no_decr.pstep.induct with
  | case1 T b ih =>
    obtain ⟨ihs, ihc⟩ := ih hr
    refine ⟨?_, fun j h => ?_⟩
    · rw [Sb_subst_var_no_decr.pstep.eq_1, Impl.pstep.eq_1, ihs]
    · simp only [hasFree] at h; simp only [sbRed_abs, hasFree]; exact ihc _ h
  | case2 T b a ihb iha =>
    simp only [redexBodiesClosed, redexOK, Bool.and_eq_true, Bool.not_eq_true'] at hr
    obtain ⟨⟨hb1, hrb⟩, hra⟩ := hr
    obtain ⟨ihbs, ihbc⟩ := ihb hrb
    obtain ⟨ihas, ihac⟩ := iha hra
    have hsub : ∀ s, Sb_subst_var_no_decr.subst (sbRed b) 0 s = Impl.subst (sbRed b) 0 s :=
      fun s => subst_eq_of_closed _ _ 0 (ihbc 1 hb1)
    refine ⟨?_, fun j h => ?_⟩
    · rw [Sb_subst_var_no_decr.pstep.eq_2, Impl.pstep.eq_2, ← ihbs, ← ihas, ← fromMaybe_eq]
      exact congrArg some (hsub _)
    · simp only [hasFree, Bool.or_eq_false_iff] at h
      rw [sbRed_app_abs, hsub]
      exact implSubst_closed _ _ 0 j (Nat.zero_le j) (ihbc _ h.1) (ihac _ h.2)
  | case3 a c hne _ _ iha ihc | case4 a c hne _ iha ihc =>
    simp only [redexBodiesClosed, Bool.and_eq_true] at hr
    obtain ⟨ihas, ihac⟩ := iha hr.1.2
    obtain ⟨ihcs, ihcc⟩ := ihc hr.2
    refine ⟨?_, fun j h => ?_⟩
    · rw [Sb_subst_var_no_decr.pstep.eq_3 _ _ hne, Impl.pstep.eq_3 _ _ hne, ihas, ihcs]
      cases Impl.pstep a <;> cases Impl.pstep c <;> rfl
    · simp only [hasFree, Bool.or_eq_false_iff] at h
      simp only [sbRed_app c hne, hasFree, ihac _ h.1, ihcc _ h.2, Bool.or_self]
  | case5 T b ih =>
    obtain ⟨ihs, ihc⟩ := ih hr
    refine ⟨?_, fun j h => ?_⟩
    · rw [Sb_subst_var_no_decr.pstep.eq_4, Impl.pstep.eq_4, ihs]
    · simp only [hasFree] at h; simp only [sbRed_tabs, hasFree]; exact ihc _ h
  | case6 T u P ih =>
    obtain ⟨ihs, ihc⟩ := ih hr
    refine ⟨?_, fun j h => ?_⟩
    · rw [Sb_subst_var_no_decr.pstep.eq_5, Impl.pstep.eq_5, ihs, fromMaybe_eq, substTyp_eq]
    · simp only [hasFree] at h; rw [sbRed_tapp_tabs, hasFree_substTyp]; exact ihc _ h
  | case7 t P hne ih =>
    obtain ⟨ihs, ihc⟩ := ih hr
    refine ⟨?_, fun j h => ?_⟩
    · rw [Sb_subst_var_no_decr.pstep.eq_6 _ _ hne, Impl.pstep.eq_6 _ _ hne, ihs]
    · simp only [hasFree] at h; simp only [sbRed_tapp P hne, hasFree]; exact ihc _ h
  | case8 t h1 _ h3 h4 _ h6 =>
    cases t with
    | Var y => exact ⟨rfl, fun _ h => h⟩
    | Abs T b => exact (h1 T b rfl).elim
    | App a c => exact (h3 a c rfl).elim
    | TAbs T b => exact (h4 T b rfl).elim
    | TApp a P => exact (h6 a P rfl).elim

end SystemF.Claims.subst_var_no_decr
