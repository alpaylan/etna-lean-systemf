import EtnaLean.SystemF.Variants.Sb_tsubst_all_no_tshift
import EtnaLean.SystemF.Variants.Sf
/-!
# SystemF/tsubst_all_no_tshift: the helpers the mutation does not touch

The mutant changes only the `All` branch of `tsubst` (the substituted type is not shifted under
the binder). Every helper that does not call `tsubst` is the same function in
`Sb_tsubst_all_no_tshift` and in `Sf` (= `Impl`): `tshift`, `shift`, `shiftTyp`, `subst`,
`getBound`, `getVar`, `wfTyp`, `wfEnv`, `promoteTVar`, `subCheck`.
The functions that call `tsubst` (`substTyp`, so `pstep`; `getTyp`, so `typeCheck`) differ.
-/

namespace SystemF.Claims.tsubst_all_no_tshift
open SystemF Typ Term Env

namespace Sb
export SystemF.Sb_tsubst_all_no_tshift (tshift shift shiftTyp tsubst subst substTyp fromMaybe pstep
  getVar getBound wfTyp wfEnv promoteTVar subCheck getTyp typeCheck)
end Sb

/-- Close `(match a with ...) = (match a with ...)` where the two sides use the two modules' own
(equal) matchers: split both and simplify. -/
local macro "matchers" : tactic => `(tactic| ((repeat' split) <;> simp_all))

theorem tshift_eq : Sb.tshift = Sf.tshift := by
  funext x ty
  induction ty generalizing x <;>
    simp [Sb_tsubst_all_no_tshift.tshift, Impl.tshift, *]

theorem shift_eq : Sb.shift = Sf.shift := by
  funext x t
  induction t generalizing x <;>
    simp [Sb_tsubst_all_no_tshift.shift, Impl.shift, *]

theorem shiftTyp_eq : Sb.shiftTyp = Sf.shiftTyp := by
  funext x t
  induction t generalizing x <;>
    simp [Sb_tsubst_all_no_tshift.shiftTyp, Impl.shiftTyp, tshift_eq, *]

theorem subst_eq : Sb.subst = Sf.subst := by
  funext t x t'
  induction t generalizing x t' <;>
    simp [Sb_tsubst_all_no_tshift.subst, Impl.subst, shift_eq, shiftTyp_eq, *]

theorem getBound_eq : Sb.getBound = Sf.getBound := by
  funext e x
  induction e generalizing x <;>
    simp [Sb_tsubst_all_no_tshift.getBound, Impl.getBound, tshift_eq, *] <;> matchers

theorem getVar_eq : Sb.getVar = Sf.getVar := by
  funext e x
  induction e generalizing x with
  | Empty => rfl
  | EVar e ty ih => cases x <;> simp [Sb_tsubst_all_no_tshift.getVar, Impl.getVar, ih]
  | EBound e ty ih => simp [Sb_tsubst_all_no_tshift.getVar, Impl.getVar, tshift_eq, ih] <;> matchers

theorem wfTyp_eq : Sb.wfTyp = Sf.wfTyp := by
  funext e ty
  induction ty generalizing e <;>
    simp [Sb_tsubst_all_no_tshift.wfTyp, Impl.wfTyp, getBound_eq, *] <;> matchers

theorem wfEnv_eq : Sb.wfEnv = Sf.wfEnv := by
  funext e
  induction e <;> simp [Sb_tsubst_all_no_tshift.wfEnv, Impl.wfEnv, wfTyp_eq, *]

theorem promoteTVar_eq : Sb.promoteTVar = Sf.promoteTVar := by
  funext n e ty
  induction n generalizing ty with
  | zero => rfl
  | succ n ih =>
    cases ty <;>
      simp [Sb_tsubst_all_no_tshift.promoteTVar, Impl.promoteTVar, getBound_eq, wfTyp_eq,
        wfEnv_eq, ih] <;> matchers

theorem subCheck_eq : Sb.subCheck = Sf.subCheck := by
  funext n e S T
  induction n generalizing e S T with
  | zero => rfl
  | succ n ih =>
    cases S <;> cases T <;>
      simp [Sb_tsubst_all_no_tshift.subCheck, Impl.subCheck, getBound_eq, wfTyp_eq, wfEnv_eq, ih] <;>
      matchers

end SystemF.Claims.tsubst_all_no_tshift
