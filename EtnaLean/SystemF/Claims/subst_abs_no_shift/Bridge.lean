import EtnaLean.SystemF.Variants.Sb_subst_abs_no_shift
import EtnaLean.SystemF.Variants.Sf
/-!
# SystemF/subst_abs_no_shift: the buggy code's unchanged definitions are the base code's

The mutation changes only `subst` (its `Abs` case). Every other definition of
`SystemF.Sb_subst_abs_no_shift` is a generated copy of `SystemF.Impl` (= `SystemF.Sf`), so it
equals the base definition; in particular the whole type checker (`getVar`, `getBound`, `wf*`,
`promoteTVar`, `subCheck`, `getTyp`, `typeCheck`), which never calls `subst`.
-/

namespace SystemF.Claims.subst_abs_no_shift.Bridge
open SystemF Typ Term Env

theorem tshift_eq : Sb_subst_abs_no_shift.tshift = Impl.tshift := by
  funext x T
  induction T generalizing x <;> simp_all [Sb_subst_abs_no_shift.tshift, Impl.tshift]

theorem tsubst_eq : Sb_subst_abs_no_shift.tsubst = Impl.tsubst := by
  funext T x P
  induction T generalizing x P <;>
    simp_all [Sb_subst_abs_no_shift.tsubst, Impl.tsubst, tshift_eq]

theorem shift_eq : Sb_subst_abs_no_shift.shift = Impl.shift := by
  funext x t
  induction t generalizing x <;> simp_all [Sb_subst_abs_no_shift.shift, Impl.shift]

theorem shiftTyp_eq : Sb_subst_abs_no_shift.shiftTyp = Impl.shiftTyp := by
  funext x t
  induction t generalizing x <;>
    simp_all [Sb_subst_abs_no_shift.shiftTyp, Impl.shiftTyp, tshift_eq]

theorem substTyp_eq : Sb_subst_abs_no_shift.substTyp = Impl.substTyp := by
  funext t x T
  induction t generalizing x T <;>
    simp_all [Sb_subst_abs_no_shift.substTyp, Impl.substTyp, tshift_eq, tsubst_eq]

theorem fromMaybe_eq : @Sb_subst_abs_no_shift.fromMaybe Term = @Impl.fromMaybe Term := by
  funext a o
  cases o <;> rfl

theorem getVar_eq : Sb_subst_abs_no_shift.getVar = Impl.getVar := by
  funext e x
  induction e generalizing x with
  | Empty => rfl
  | EVar e T ih => cases x <;> simp [Sb_subst_abs_no_shift.getVar, Impl.getVar, ih]
  | EBound e T ih => simp [Sb_subst_abs_no_shift.getVar, Impl.getVar, ih, tshift_eq] <;> rfl

theorem getBound_eq : Sb_subst_abs_no_shift.getBound = Impl.getBound := by
  funext e x
  induction e generalizing x with
  | Empty => rfl
  | EVar e T ih => simp [Sb_subst_abs_no_shift.getBound, Impl.getBound, ih]
  | EBound e T ih => simp [Sb_subst_abs_no_shift.getBound, Impl.getBound, ih, tshift_eq] <;> rfl

theorem wfTyp_eq : Sb_subst_abs_no_shift.wfTyp = Impl.wfTyp := by
  funext e T
  induction T generalizing e <;>
    simp_all [Sb_subst_abs_no_shift.wfTyp, Impl.wfTyp, getBound_eq] <;> rfl

theorem wfEnv_eq : Sb_subst_abs_no_shift.wfEnv = Impl.wfEnv := by
  funext e
  induction e <;> simp_all [Sb_subst_abs_no_shift.wfEnv, Impl.wfEnv, wfTyp_eq]

theorem promoteTVar_eq : Sb_subst_abs_no_shift.promoteTVar = Impl.promoteTVar := by
  funext n
  induction n with
  | zero => funext e T; rfl
  | succ n ih =>
    funext e T
    cases T <;>
      simp [Sb_subst_abs_no_shift.promoteTVar, Impl.promoteTVar, ih, getBound_eq, wfEnv_eq,
        wfTyp_eq] <;> rfl

theorem subCheck_eq : Sb_subst_abs_no_shift.subCheck = Impl.subCheck := by
  funext n
  induction n with
  | zero => funext e S T; rfl
  | succ n ih =>
    funext e S T
    cases S <;> cases T <;>
      simp [Sb_subst_abs_no_shift.subCheck, Impl.subCheck, ih, getBound_eq, wfEnv_eq, wfTyp_eq] <;> rfl

theorem getTyp_eq : Sb_subst_abs_no_shift.getTyp = Impl.getTyp := by
  funext f e t
  induction t generalizing e <;>
    simp_all [Sb_subst_abs_no_shift.getTyp, Impl.getTyp, getVar_eq, wfEnv_eq, promoteTVar_eq,
      subCheck_eq, tsubst_eq] <;> rfl

theorem typeCheck_eq : Sb_subst_abs_no_shift.typeCheck = Impl.typeCheck := by
  funext e t T
  simp [Sb_subst_abs_no_shift.typeCheck, Impl.typeCheck, getTyp_eq, subCheck_eq] <;> rfl

end SystemF.Claims.subst_abs_no_shift.Bridge
