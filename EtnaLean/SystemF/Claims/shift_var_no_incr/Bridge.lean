import EtnaLean.SystemF.Variants.Sb_shift_var_no_incr
import EtnaLean.SystemF.Variants.SpecLibSb_shift_var_no_incr
import EtnaLean.SystemF.Variants.Sf
import EtnaLean.SystemF.Variants.SpecLibSf
/-!
# SystemF/shift_var_no_incr: the buggy checker is the base checker

The mutation changes only `shift` (its `Var` case returns `Var y` instead of incrementing). The
type checker (`getVar`, `getBound`, `wfTyp`, `wfEnv`, `promoteTVar`, `subCheck`, `getTyp`,
`typeCheck`) never calls `shift`, so each of its functions is equal, as a function, to the base
code's (`SystemF.Impl`, which `SystemF.Sf` exports). The same holds for the term-level type
operations `shiftTyp` / `substTyp` and for `fromMaybe`, used by `pstep`.
-/

namespace SystemF.Claims.shift_var_no_incr
open SystemF Typ Term Env

theorem tshift_eq : Sb_shift_var_no_incr.tshift = Impl.tshift := by
  funext x T
  induction T generalizing x <;> simp [Sb_shift_var_no_incr.tshift, Impl.tshift, *]

theorem tsubst_eq : Sb_shift_var_no_incr.tsubst = Impl.tsubst := by
  funext T x U
  induction T generalizing x U <;> simp [Sb_shift_var_no_incr.tsubst, Impl.tsubst, tshift_eq, *]

theorem shiftTyp_eq : Sb_shift_var_no_incr.shiftTyp = Impl.shiftTyp := by
  funext x t
  induction t generalizing x <;> simp [Sb_shift_var_no_incr.shiftTyp, Impl.shiftTyp, tshift_eq, *]

theorem substTyp_eq : Sb_shift_var_no_incr.substTyp = Impl.substTyp := by
  funext t x T
  induction t generalizing x T <;>
    simp [Sb_shift_var_no_incr.substTyp, Impl.substTyp, tshift_eq, tsubst_eq, *]

theorem fromMaybe_eq : @Sb_shift_var_no_incr.fromMaybe = @Impl.fromMaybe := by
  funext α a o
  cases o <;> rfl

theorem getVar_eq : Sb_shift_var_no_incr.getVar = Impl.getVar := by
  funext e x
  induction e generalizing x with
  | Empty => rfl
  | EVar e T ih => cases x <;> simp [Sb_shift_var_no_incr.getVar, Impl.getVar, ih]
  | EBound e T ih => simp [Sb_shift_var_no_incr.getVar, Impl.getVar, ih, tshift_eq] <;> rfl

theorem getBound_eq : Sb_shift_var_no_incr.getBound = Impl.getBound := by
  funext e x
  induction e generalizing x with
  | Empty => rfl
  | EVar e T ih => simp [Sb_shift_var_no_incr.getBound, Impl.getBound, ih]
  | EBound e T ih =>
    cases x <;> simp [Sb_shift_var_no_incr.getBound, Impl.getBound, ih, tshift_eq] <;> rfl

theorem wfTyp_eq : Sb_shift_var_no_incr.wfTyp = Impl.wfTyp := by
  funext e T
  induction T generalizing e <;>
    simp [Sb_shift_var_no_incr.wfTyp, Impl.wfTyp, getBound_eq, *] <;> rfl

theorem wfEnv_eq : Sb_shift_var_no_incr.wfEnv = Impl.wfEnv := by
  funext e
  induction e <;> simp [Sb_shift_var_no_incr.wfEnv, Impl.wfEnv, wfTyp_eq, *]

theorem promoteTVar_eq : Sb_shift_var_no_incr.promoteTVar = Impl.promoteTVar := by
  funext n e T
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    cases T <;>
      simp [Sb_shift_var_no_incr.promoteTVar, Impl.promoteTVar, getBound_eq, wfEnv_eq, wfTyp_eq, ih] <;> rfl

theorem subCheck_eq : Sb_shift_var_no_incr.subCheck = Impl.subCheck := by
  funext n e S T
  induction n generalizing e S T with
  | zero => rfl
  | succ n ih =>
    cases S <;> cases T <;>
      simp [Sb_shift_var_no_incr.subCheck, Impl.subCheck, getBound_eq, wfEnv_eq, wfTyp_eq, ih] <;> rfl

theorem getTyp_eq : Sb_shift_var_no_incr.getTyp = Impl.getTyp := by
  funext f e t
  induction t generalizing e <;>
    simp [Sb_shift_var_no_incr.getTyp, Impl.getTyp, getVar_eq, wfEnv_eq, promoteTVar_eq,
      subCheck_eq, tsubst_eq, *] <;> rfl

theorem typeCheck_eq : Sb_shift_var_no_incr.typeCheck = Impl.typeCheck := by
  funext e t T
  simp [Sb_shift_var_no_incr.typeCheck, Impl.typeCheck, getTyp_eq, subCheck_eq] <;> rfl

theorem mtypeCheck_eq : SpecLibSb_shift_var_no_incr.mtypeCheck = SpecLib.mtypeCheck := by
  funext o T
  cases o <;> simp [SpecLibSb_shift_var_no_incr.mtypeCheck, SpecLib.mtypeCheck, typeCheck_eq]

end SystemF.Claims.shift_var_no_incr
