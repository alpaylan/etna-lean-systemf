import EtnaLean.SystemF.Variants.Sb_tsubst_tvar_over_shift
import EtnaLean.SystemF.Variants.Sf
/-!
# SystemF/tsubst_tvar_over_shift: the parts of the buggy code that the mutation does not touch

The mutant changes only `tsubst` (its `TVar` case). Every definition that does not call `tsubst`
is textually the base code, so it equals the base constant (`SystemF.Impl.*`, which `SystemF.Sf`
exports). These equalities let the claims use `EtnaLean/SystemF/Lib/` for the buggy checker's
`subCheck` / `wfTyp` / `wfEnv`. `tsubst`, `substTyp`, `pstep` and `getTyp` are *not* bridged:
they differ.
-/

namespace SystemF.Claims.tsubst_tvar_over_shift
open SystemF Typ Term Env

namespace Bridge

theorem tshift_eq : Sb_tsubst_tvar_over_shift.tshift = Impl.tshift := by
  funext x ty
  induction ty generalizing x <;>
    simp_all [Sb_tsubst_tvar_over_shift.tshift, Impl.tshift]

theorem shift_eq : Sb_tsubst_tvar_over_shift.shift = Impl.shift := by
  funext x t
  induction t generalizing x <;>
    simp_all [Sb_tsubst_tvar_over_shift.shift, Impl.shift]

theorem shiftTyp_eq : Sb_tsubst_tvar_over_shift.shiftTyp = Impl.shiftTyp := by
  funext x t
  induction t generalizing x <;>
    simp_all [Sb_tsubst_tvar_over_shift.shiftTyp, Impl.shiftTyp, tshift_eq]

theorem subst_eq : Sb_tsubst_tvar_over_shift.subst = Impl.subst := by
  funext t x t'
  induction t generalizing x t' <;>
    simp_all [Sb_tsubst_tvar_over_shift.subst, Impl.subst, shift_eq, shiftTyp_eq]

theorem fromMaybe_eq {α : Type} : @Sb_tsubst_tvar_over_shift.fromMaybe α = @Impl.fromMaybe α := by
  funext a o
  cases o <;> rfl

theorem getBound_eq : Sb_tsubst_tvar_over_shift.getBound = Impl.getBound := by
  funext e x
  induction e generalizing x <;>
    simp_all [Sb_tsubst_tvar_over_shift.getBound, Impl.getBound, tshift_eq] <;> split <;> simp_all

theorem getVar_eq : Sb_tsubst_tvar_over_shift.getVar = Impl.getVar := by
  funext e x
  induction e generalizing x with
  | Empty => rfl
  | EVar e ty ih =>
    cases x <;> simp_all [Sb_tsubst_tvar_over_shift.getVar, Impl.getVar]
  | EBound e ty ih =>
    simp only [Sb_tsubst_tvar_over_shift.getVar, Impl.getVar, tshift_eq, ih]
    split <;> simp_all

theorem wfTyp_eq : Sb_tsubst_tvar_over_shift.wfTyp = Impl.wfTyp := by
  funext e ty
  induction ty generalizing e <;>
    simp_all [Sb_tsubst_tvar_over_shift.wfTyp, Impl.wfTyp, getBound_eq] <;> split <;> simp_all

theorem wfEnv_eq : Sb_tsubst_tvar_over_shift.wfEnv = Impl.wfEnv := by
  funext e
  induction e <;> simp_all [Sb_tsubst_tvar_over_shift.wfEnv, Impl.wfEnv, wfTyp_eq]

theorem subCheck_eq : Sb_tsubst_tvar_over_shift.subCheck = Impl.subCheck := by
  funext n
  induction n with
  | zero => funext e a b; rfl
  | succ n ih =>
    funext e a b
    cases a <;> cases b <;>
      simp [Sb_tsubst_tvar_over_shift.subCheck, Impl.subCheck, ih, getBound_eq, wfEnv_eq, wfTyp_eq] <;>
      repeat (split <;> try simp_all)

theorem promoteTVar_eq : Sb_tsubst_tvar_over_shift.promoteTVar = Impl.promoteTVar := by
  funext n
  induction n with
  | zero => funext e a; rfl
  | succ n ih =>
    funext e a
    cases a <;>
      simp [Sb_tsubst_tvar_over_shift.promoteTVar, Impl.promoteTVar, ih, getBound_eq, wfEnv_eq,
        wfTyp_eq] <;>
      split <;> simp_all

end Bridge
end SystemF.Claims.tsubst_tvar_over_shift
