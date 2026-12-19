import EtnaLean.SystemF.Variants.Sb_shift_var_all
import EtnaLean.SystemF.Variants.Sf
/-!
# SystemF/shift_var_all: the buggy type checker is the base type checker

The mutation `shift_var_all` changes only the `Var` case of the term shift `shift`. The type
checker (`getVar`, `getBound`, `wf*`, `promoteTVar`, `subCheck`, `getTyp`, `typeCheck`) and the type
operations (`tshift`, `tsubst`, `shiftTyp`, `substTyp`) never call `shift`, so they are equal to the
base code's (`SystemF.Impl`, which `SystemF.Sf` exports). Each equality is `funext` and induction
along the definition.
-/

namespace SystemF.Claims.shift_var_all
open SystemF Typ Term Env

theorem tshift_eq : Sb_shift_var_all.tshift = Impl.tshift := by
  funext x T
  induction T generalizing x <;> simp [Sb_shift_var_all.tshift, Impl.tshift, *]

theorem tsubst_eq : Sb_shift_var_all.tsubst = Impl.tsubst := by
  funext T x P
  induction T generalizing x P <;> simp [Sb_shift_var_all.tsubst, Impl.tsubst, tshift_eq, *]

theorem shiftTyp_eq : Sb_shift_var_all.shiftTyp = Impl.shiftTyp := by
  funext x t
  induction t generalizing x <;> simp [Sb_shift_var_all.shiftTyp, Impl.shiftTyp, tshift_eq, *]

theorem substTyp_eq : Sb_shift_var_all.substTyp = Impl.substTyp := by
  funext t x P
  induction t generalizing x P <;>
    simp [Sb_shift_var_all.substTyp, Impl.substTyp, tshift_eq, tsubst_eq, *]

theorem getVar_eq : Sb_shift_var_all.getVar = Impl.getVar := by
  funext e x
  induction e generalizing x with
  | Empty => rfl
  | EVar e T ih => cases x <;> simp [Sb_shift_var_all.getVar, Impl.getVar, ih]
  | EBound e T ih =>
    simp only [Sb_shift_var_all.getVar, Impl.getVar, ih, tshift_eq]
    cases Impl.getVar e x <;> rfl

theorem getBound_eq : Sb_shift_var_all.getBound = Impl.getBound := by
  funext e x
  induction e generalizing x with
  | Empty => rfl
  | EVar e T ih => simp [Sb_shift_var_all.getBound, Impl.getBound, ih]
  | EBound e T ih =>
    simp only [Sb_shift_var_all.getBound, Impl.getBound, ih, tshift_eq]
    split <;> split <;> simp_all

theorem wfTyp_eq : Sb_shift_var_all.wfTyp = Impl.wfTyp := by
  funext e T
  induction T generalizing e with
  | TVar x => simp only [Sb_shift_var_all.wfTyp, Impl.wfTyp, getBound_eq]; cases Impl.getBound e x <;> rfl
  | _ => simp [Sb_shift_var_all.wfTyp, Impl.wfTyp, *]

theorem wfEnv_eq : Sb_shift_var_all.wfEnv = Impl.wfEnv := by
  funext e
  induction e <;> simp [Sb_shift_var_all.wfEnv, Impl.wfEnv, wfTyp_eq, *]

theorem promoteTVar_eq : Sb_shift_var_all.promoteTVar = Impl.promoteTVar := by
  funext n e T
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    cases T with
    | TVar x =>
      simp only [Sb_shift_var_all.promoteTVar, Impl.promoteTVar, getBound_eq, ih]
      cases Impl.getBound e x <;> rfl
    | _ => simp [Sb_shift_var_all.promoteTVar, Impl.promoteTVar, wfTyp_eq, wfEnv_eq]

theorem subCheck_eq : Sb_shift_var_all.subCheck = Impl.subCheck := by
  funext n e S T
  induction n generalizing e S T with
  | zero => rfl
  | succ n ih =>
    cases S <;> cases T <;> simp only [Sb_shift_var_all.subCheck, Impl.subCheck, getBound_eq,
      wfTyp_eq, wfEnv_eq, ih] <;> (repeat' split) <;> simp_all

theorem getTyp_eq : Sb_shift_var_all.getTyp = Impl.getTyp := by
  funext n e t
  induction t generalizing e with
  | Var x => simp [Sb_shift_var_all.getTyp, Impl.getTyp, wfEnv_eq, getVar_eq]
  | Abs T t ih =>
    simp only [Sb_shift_var_all.getTyp, Impl.getTyp, ih]; cases Impl.getTyp n (EVar e T) t <;> rfl
  | App t1 t2 ih1 ih2 =>
    simp only [Sb_shift_var_all.getTyp, Impl.getTyp, ih1, ih2, promoteTVar_eq, subCheck_eq]
    (repeat' split) <;> simp_all
  | TAbs T t ih =>
    simp only [Sb_shift_var_all.getTyp, Impl.getTyp, ih]; cases Impl.getTyp n (EBound e T) t <;> rfl
  | TApp t T ih =>
    simp only [Sb_shift_var_all.getTyp, Impl.getTyp, ih, promoteTVar_eq, subCheck_eq, tsubst_eq]
    (repeat' split) <;> simp_all

theorem typeCheck_eq : Sb_shift_var_all.typeCheck = Impl.typeCheck := by
  funext e t T
  simp only [Sb_shift_var_all.typeCheck, Impl.typeCheck, getTyp_eq, subCheck_eq]
  cases Impl.getTyp 1000 e t <;> rfl

end SystemF.Claims.shift_var_all
