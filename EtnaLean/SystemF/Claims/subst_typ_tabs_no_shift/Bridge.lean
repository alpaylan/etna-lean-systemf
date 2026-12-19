import EtnaLean.SystemF.Variants.Sb_subst_typ_tabs_no_shift
import EtnaLean.SystemF.Variants.Sf
/-!
# SystemF/subst_typ_tabs_no_shift: the buggy copy agrees with the base code outside `substTyp`

`SystemF.Sb_subst_typ_tabs_no_shift` is a generated copy of `Impl.lean` with the variant
`subst_typ_tabs_no_shift` active, which changes only the `TAbs` clause of `substTyp` (it recurses
with `ty` where the base code has `tshift 0 ty`). Every other definition except `substTyp` and
`pstep` is textually the base one, but a different constant; these lemmas identify them with
`SystemF.Impl` (= `SystemF.Sf`). In particular the whole type checker (`getTyp`, `typeCheck`, and
what they call) is the base checker: it never calls `substTyp`.
-/

namespace SystemF.Claims.subst_typ_tabs_no_shift.Bridge
open SystemF Typ Term Env

theorem tshift_eq : Sb_subst_typ_tabs_no_shift.tshift = Impl.tshift := by
  funext x ty
  induction ty generalizing x with
  | Top => rfl
  | TVar y => rfl
  | Arr a b iha ihb => simp [Sb_subst_typ_tabs_no_shift.tshift, Impl.tshift, iha, ihb]
  | All a b iha ihb => simp [Sb_subst_typ_tabs_no_shift.tshift, Impl.tshift, iha, ihb]

theorem tsubst_eq : Sb_subst_typ_tabs_no_shift.tsubst = Impl.tsubst := by
  funext ty x u
  induction ty generalizing x u with
  | Top => rfl
  | TVar y => rfl
  | Arr a b iha ihb => simp [Sb_subst_typ_tabs_no_shift.tsubst, Impl.tsubst, iha, ihb]
  | All a b iha ihb => simp [Sb_subst_typ_tabs_no_shift.tsubst, Impl.tsubst, iha, ihb, tshift_eq]

theorem shift_eq : Sb_subst_typ_tabs_no_shift.shift = Impl.shift := by
  funext x t
  induction t generalizing x with
  | Var y => rfl
  | Abs a b ih => simp [Sb_subst_typ_tabs_no_shift.shift, Impl.shift, ih]
  | App a b iha ihb => simp [Sb_subst_typ_tabs_no_shift.shift, Impl.shift, iha, ihb]
  | TAbs a b ih => simp [Sb_subst_typ_tabs_no_shift.shift, Impl.shift, ih]
  | TApp a b ih => simp [Sb_subst_typ_tabs_no_shift.shift, Impl.shift, ih]

theorem shiftTyp_eq : Sb_subst_typ_tabs_no_shift.shiftTyp = Impl.shiftTyp := by
  funext x t
  induction t generalizing x with
  | Var y => rfl
  | Abs a b ih => simp [Sb_subst_typ_tabs_no_shift.shiftTyp, Impl.shiftTyp, ih, tshift_eq]
  | App a b iha ihb => simp [Sb_subst_typ_tabs_no_shift.shiftTyp, Impl.shiftTyp, iha, ihb]
  | TAbs a b ih => simp [Sb_subst_typ_tabs_no_shift.shiftTyp, Impl.shiftTyp, ih, tshift_eq]
  | TApp a b ih => simp [Sb_subst_typ_tabs_no_shift.shiftTyp, Impl.shiftTyp, ih, tshift_eq]

theorem subst_eq : Sb_subst_typ_tabs_no_shift.subst = Impl.subst := by
  funext t x u
  induction t generalizing x u with
  | Var y => rfl
  | Abs a b ih => simp [Sb_subst_typ_tabs_no_shift.subst, Impl.subst, ih, shift_eq]
  | App a b iha ihb => simp [Sb_subst_typ_tabs_no_shift.subst, Impl.subst, iha, ihb]
  | TAbs a b ih => simp [Sb_subst_typ_tabs_no_shift.subst, Impl.subst, ih, shiftTyp_eq]
  | TApp a b ih => simp [Sb_subst_typ_tabs_no_shift.subst, Impl.subst, ih]

theorem fromMaybe_eq : @Sb_subst_typ_tabs_no_shift.fromMaybe = @Impl.fromMaybe := by
  funext α a o
  cases o <;> rfl

theorem getVar_eq : Sb_subst_typ_tabs_no_shift.getVar = Impl.getVar := by
  funext e x
  induction e generalizing x with
  | Empty => rfl
  | EVar e ty ih =>
    cases x with
    | zero => rfl
    | succ x => simp [Sb_subst_typ_tabs_no_shift.getVar, Impl.getVar, ih]
  | EBound e ty ih =>
    simp only [Sb_subst_typ_tabs_no_shift.getVar, Impl.getVar, ih, tshift_eq]
    cases Impl.getVar e x <;> rfl

theorem getBound_eq : Sb_subst_typ_tabs_no_shift.getBound = Impl.getBound := by
  funext e x
  induction e generalizing x with
  | Empty => rfl
  | EVar e ty ih => simp [Sb_subst_typ_tabs_no_shift.getBound, Impl.getBound, ih]
  | EBound e ty ih =>
    simp only [Sb_subst_typ_tabs_no_shift.getBound, Impl.getBound, ih, tshift_eq]
    cases (if x = 0 then some ty else Impl.getBound e (x - 1)) <;> rfl

theorem wfTyp_eq : Sb_subst_typ_tabs_no_shift.wfTyp = Impl.wfTyp := by
  funext e ty
  induction ty generalizing e with
  | Top => rfl
  | TVar y =>
    simp only [Sb_subst_typ_tabs_no_shift.wfTyp, Impl.wfTyp, getBound_eq]
    cases Impl.getBound e y <;> rfl
  | Arr a b iha ihb => simp [Sb_subst_typ_tabs_no_shift.wfTyp, Impl.wfTyp, iha, ihb]
  | All a b iha ihb => simp [Sb_subst_typ_tabs_no_shift.wfTyp, Impl.wfTyp, iha, ihb]

theorem wfEnv_eq : Sb_subst_typ_tabs_no_shift.wfEnv = Impl.wfEnv := by
  funext e
  induction e with
  | Empty => rfl
  | EVar e ty ih => simp [Sb_subst_typ_tabs_no_shift.wfEnv, Impl.wfEnv, ih, wfTyp_eq]
  | EBound e ty ih => simp [Sb_subst_typ_tabs_no_shift.wfEnv, Impl.wfEnv, ih, wfTyp_eq]

theorem promoteTVar_eq : Sb_subst_typ_tabs_no_shift.promoteTVar = Impl.promoteTVar := by
  funext n e ty
  induction n generalizing ty with
  | zero => rfl
  | succ n ih =>
    cases ty with
    | TVar y =>
      simp only [Sb_subst_typ_tabs_no_shift.promoteTVar, Impl.promoteTVar, ih, getBound_eq]
      cases Impl.getBound e y <;> rfl
    | _ =>
      simp [Sb_subst_typ_tabs_no_shift.promoteTVar, Impl.promoteTVar, wfEnv_eq, wfTyp_eq]

theorem subCheck_eq : Sb_subst_typ_tabs_no_shift.subCheck = Impl.subCheck := by
  funext n e s t
  induction n generalizing e s t with
  | zero => rfl
  | succ n ih =>
    cases s <;> cases t <;>
      simp only [Sb_subst_typ_tabs_no_shift.subCheck, Impl.subCheck, ih, getBound_eq, wfEnv_eq,
        wfTyp_eq] <;>
      split <;> (try rfl) <;> rename_i x y <;> cases Impl.getBound e x <;> rfl

theorem getTyp_eq : Sb_subst_typ_tabs_no_shift.getTyp = Impl.getTyp := by
  funext n e t
  induction t generalizing e with
  | Var y => simp [Sb_subst_typ_tabs_no_shift.getTyp, Impl.getTyp, wfEnv_eq, getVar_eq]
  | Abs a b ih =>
    simp only [Sb_subst_typ_tabs_no_shift.getTyp, Impl.getTyp, ih]
    cases Impl.getTyp n (EVar e a) b <;> rfl
  | App a b iha ihb =>
    simp only [Sb_subst_typ_tabs_no_shift.getTyp, Impl.getTyp, iha, ihb, promoteTVar_eq, subCheck_eq]
    cases Impl.getTyp n e a with
    | none => rfl
    | some ty1 =>
      dsimp only
      cases Impl.promoteTVar n e ty1 with
      | none => rfl
      | some p => cases p <;> (try rfl) <;> cases Impl.getTyp n e b <;> rfl
  | TAbs a b ih =>
    simp only [Sb_subst_typ_tabs_no_shift.getTyp, Impl.getTyp, ih]
    cases Impl.getTyp n (EBound e a) b <;> rfl
  | TApp a b ih =>
    simp only [Sb_subst_typ_tabs_no_shift.getTyp, Impl.getTyp, ih, promoteTVar_eq, subCheck_eq,
      tsubst_eq]
    cases Impl.getTyp n e a with
    | none => rfl
    | some ty1 =>
      dsimp only
      cases Impl.promoteTVar n e ty1 with
      | none => rfl
      | some p => cases p <;> rfl

theorem typeCheck_eq : Sb_subst_typ_tabs_no_shift.typeCheck = Impl.typeCheck := by
  funext e t ty
  simp only [Sb_subst_typ_tabs_no_shift.typeCheck, Impl.typeCheck, getTyp_eq, subCheck_eq]
  cases Impl.getTyp 1000 e t <;> rfl

end SystemF.Claims.subst_typ_tabs_no_shift.Bridge
