import EtnaLean.SystemF.Variants.Sb_subst_var_flip
import EtnaLean.SystemF.Variants.Sf
/-!
# SystemF/subst_var_flip: the buggy checker is the base checker

The mutation `subst_var_flip` changes only `subst`, which no part of the type checker calls. So the
buggy `tshift`, `tsubst`, `getVar`, `getBound`, `wfTyp`, `wfEnv`, `promoteTVar`, `subCheck`,
`getTyp` and `typeCheck` (and `shift`, `shiftTyp`, used by `subst`) equal the base ones
(`SystemF.Sf`, i.e. `SystemF.Impl`). Each equality follows the two (textually identical)
definitions by induction.
-/

namespace SystemF.Claims.subst_var_flip
open SystemF Typ Term Env

namespace Bridge

/-- Close `match d with … = match d with …` between two copies of the same matcher: split every
match and let `simp_all` line the branches up. -/
macro "split_matches" : tactic => `(tactic| (repeat' split) <;> simp_all)

theorem tshift_eq : Sb_subst_var_flip.tshift = Sf.tshift := by
  funext x T
  induction T generalizing x <;> simp [Sb_subst_var_flip.tshift, Impl.tshift, *]

theorem tsubst_eq : Sb_subst_var_flip.tsubst = Sf.tsubst := by
  funext T x P
  induction T generalizing x P <;> simp [Sb_subst_var_flip.tsubst, Impl.tsubst, tshift_eq, *]

theorem shift_eq : Sb_subst_var_flip.shift = Sf.shift := by
  funext x t
  induction t generalizing x <;> simp [Sb_subst_var_flip.shift, Impl.shift, *]

theorem shiftTyp_eq : Sb_subst_var_flip.shiftTyp = Sf.shiftTyp := by
  funext x t
  induction t generalizing x <;> simp [Sb_subst_var_flip.shiftTyp, Impl.shiftTyp, tshift_eq, *]

theorem substTyp_eq : Sb_subst_var_flip.substTyp = Sf.substTyp := by
  funext t x P
  induction t generalizing x P <;>
    simp [Sb_subst_var_flip.substTyp, Impl.substTyp, tsubst_eq, tshift_eq, *]

theorem getVar_eq : Sb_subst_var_flip.getVar = Sf.getVar := by
  funext e x
  induction e generalizing x with
  | Empty => rfl
  | EVar e T ih => cases x <;> simp [Sb_subst_var_flip.getVar, Impl.getVar, ih]
  | EBound e T ih =>
    simp only [Sb_subst_var_flip.getVar, Impl.getVar, ih, tshift_eq]
    split_matches

theorem getBound_eq : Sb_subst_var_flip.getBound = Sf.getBound := by
  funext e x
  induction e generalizing x with
  | Empty => rfl
  | EVar e T ih => simp [Sb_subst_var_flip.getBound, Impl.getBound, ih]
  | EBound e T ih =>
    simp only [Sb_subst_var_flip.getBound, Impl.getBound, ih, tshift_eq]
    split_matches

theorem wfTyp_eq : Sb_subst_var_flip.wfTyp = Sf.wfTyp := by
  funext e T
  induction T generalizing e <;> simp only [Sb_subst_var_flip.wfTyp, Impl.wfTyp, getBound_eq, *]
  split_matches

theorem wfEnv_eq : Sb_subst_var_flip.wfEnv = Sf.wfEnv := by
  funext e
  induction e <;> simp [Sb_subst_var_flip.wfEnv, Impl.wfEnv, wfTyp_eq, *]

theorem promoteTVar_eq : Sb_subst_var_flip.promoteTVar = Sf.promoteTVar := by
  funext n e T
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    cases T <;>
      simp only [Sb_subst_var_flip.promoteTVar, Impl.promoteTVar, getBound_eq, wfEnv_eq, wfTyp_eq, ih]
    all_goals split_matches

theorem subCheck_eq : Sb_subst_var_flip.subCheck = Sf.subCheck := by
  funext n e S T
  induction n generalizing e S T with
  | zero => rfl
  | succ n ih =>
    cases S <;> cases T <;>
      simp only [Sb_subst_var_flip.subCheck, Impl.subCheck, getBound_eq, wfEnv_eq, wfTyp_eq, ih]
    all_goals split_matches

theorem getTyp_eq : Sb_subst_var_flip.getTyp = Sf.getTyp := by
  funext n e t
  induction t generalizing e <;>
    simp only [Sb_subst_var_flip.getTyp, Impl.getTyp, getVar_eq, wfEnv_eq, promoteTVar_eq,
      subCheck_eq, tsubst_eq, *]
  all_goals split_matches

theorem typeCheck_eq : Sb_subst_var_flip.typeCheck = Sf.typeCheck := by
  funext e t T
  simp only [Sb_subst_var_flip.typeCheck, Impl.typeCheck, getTyp_eq, subCheck_eq]
  split_matches

end Bridge

end SystemF.Claims.subst_var_flip
