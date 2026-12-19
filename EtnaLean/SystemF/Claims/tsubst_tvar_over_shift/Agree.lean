import EtnaLean.SystemF.Claims.tsubst_tvar_over_shift.Pred
import EtnaLean.SystemF.Claims.tsubst_tvar_over_shift.Bridge
import EtnaLean.SystemF.Lib.Preserve
/-!
# SystemF/tsubst_tvar_over_shift: where the buggy code agrees with the base code

The buggy `tsubst T k P` maps `TVar y` with `1 ≤ y < k` to `TVar (y - 1)`; the base code keeps
it. Everywhere else they agree:

* on a type with no such variable (`innerRef k T = false`): `tsubst_clean`; on a term with no
  `TApp` and such annotations: `substTyp_clean`;
* the buggy checker calls `tsubst` only in its `TApp` rule, so on a term with no `TApp` it is the
  base checker (`getTyp_noTApp`);
* the step calls `tsubst` only at a type redex (`pstep_noTApp`), and on a term with no redex it
  does nothing (`pstep_redexFree`).
-/

namespace SystemF.Claims.tsubst_tvar_over_shift
open SystemF Typ Term Env

theorem tsubst_clean {k : Nat} {T : Typ} (P : Typ) (h : innerRef k T = false) :
    Sb_tsubst_tvar_over_shift.tsubst T k P = Impl.tsubst T k P := by
  induction T generalizing k P with
  | Top => rfl
  | TVar y =>
    simp only [innerRef, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    simp only [Sb_tsubst_tvar_over_shift.tsubst, Impl.tsubst]
    by_cases h1 : y < k
    · have : y = 0 := by omega
      subst this; simp [h1]
    · simp [h1]
  | Arr a b iha ihb =>
    simp only [innerRef, Bool.or_eq_false_iff] at h
    simp only [Sb_tsubst_tvar_over_shift.tsubst, Impl.tsubst, iha P h.1, ihb P h.2]
  | All a b iha ihb =>
    simp only [innerRef, Bool.or_eq_false_iff] at h
    simp only [Sb_tsubst_tvar_over_shift.tsubst, Impl.tsubst, Bridge.tshift_eq, iha P h.1]
    rw [Nat.add_comm 1 k, ihb _ h.2]

theorem substTyp_clean {k : Nat} {t : Term} (P : Typ) (hc : annotationsClean k t = true)
    (hn : noTApp t = true) :
    Sb_tsubst_tvar_over_shift.substTyp t k P = Impl.substTyp t k P := by
  induction t generalizing k P with
  | Var _ => rfl
  | Abs D b ih =>
    simp only [annotationsClean, Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [noTApp] at hn
    simp only [Sb_tsubst_tvar_over_shift.substTyp, Impl.substTyp, tsubst_clean P hc.1, ih P hc.2 hn]
  | App f a ihf iha =>
    simp only [annotationsClean, Bool.and_eq_true] at hc
    simp only [noTApp, Bool.and_eq_true] at hn
    simp only [Sb_tsubst_tvar_over_shift.substTyp, Impl.substTyp, ihf P hc.1 hn.1, iha P hc.2 hn.2]
  | TAbs E b ih =>
    simp only [annotationsClean, Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [noTApp] at hn
    simp only [Sb_tsubst_tvar_over_shift.substTyp, Impl.substTyp, tsubst_clean P hc.1,
      Bridge.tshift_eq]
    rw [Nat.add_comm 1 k, ih _ hc.2 hn]
  | TApp _ _ _ => simp [noTApp] at hn

theorem noTApp_substTyp (t : Term) (k : Nat) (P : Typ) :
    noTApp (Impl.substTyp t k P) = noTApp t := by
  induction t generalizing k P <;> simp_all [Impl.substTyp, noTApp]

/-- On a term with no `TApp`, the buggy checker is the base checker. -/
theorem getTyp_noTApp {n : Nat} {e : Env} {t : Term} (hn : noTApp t = true) :
    Sb_tsubst_tvar_over_shift.getTyp n e t = Impl.getTyp n e t := by
  induction t generalizing e with
  | Var x => simp only [Sb_tsubst_tvar_over_shift.getTyp, Impl.getTyp, Bridge.wfEnv_eq, Bridge.getVar_eq]
  | Abs D b ih =>
    simp only [noTApp] at hn
    simp only [Sb_tsubst_tvar_over_shift.getTyp, Impl.getTyp, ih hn]
    split <;> simp_all
  | App f a ihf iha =>
    simp only [noTApp, Bool.and_eq_true] at hn
    simp only [Sb_tsubst_tvar_over_shift.getTyp, Impl.getTyp, ihf hn.1, iha hn.2,
      Bridge.promoteTVar_eq, Bridge.subCheck_eq]
    repeat (split <;> try simp_all)
  | TAbs E b ih =>
    simp only [noTApp] at hn
    simp only [Sb_tsubst_tvar_over_shift.getTyp, Impl.getTyp, ih hn]
    split <;> simp_all
  | TApp _ _ _ => simp [noTApp] at hn

/-- A term with no redex does not step. -/
theorem pstep_redexFree {t : Term} (h : redexFree t = true) :
    Sb_tsubst_tvar_over_shift.pstep t = none := by
  induction t with
  | Var _ => rfl
  | Abs D b ih =>
    simp only [redexFree] at h
    rw [Sb_tsubst_tvar_over_shift.pstep.eq_1, ih h]; rfl
  | App f a ihf iha =>
    cases f with
    | Abs _ _ => simp [redexFree] at h
    | _ =>
      rw [Sb_tsubst_tvar_over_shift.pstep.eq_3 _ _ (by simp), ihf (by clear ihf iha; simp_all [redexFree]),
        iha (by clear ihf iha; simp_all [redexFree])]
  | TAbs E b ih =>
    simp only [redexFree] at h
    rw [Sb_tsubst_tvar_over_shift.pstep.eq_4, ih h]; rfl
  | TApp f T ih =>
    cases f with
    | TAbs _ _ => simp [redexFree] at h
    | _ =>
      rw [Sb_tsubst_tvar_over_shift.pstep.eq_6 _ _ (by simp), ih (by clear ih; simp_all [redexFree])]; rfl

end SystemF.Claims.tsubst_tvar_over_shift
