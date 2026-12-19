import EtnaLean.SystemF.Variants.Sb_get_bound_no_shift
import EtnaLean.SystemF.Variants.Sf
/-!
# SystemF/get_bound_no_shift: the helpers the mutation does not touch

The mutant changes only `getBound` (the bound is returned as stored, not shifted). Every helper
that does not call `getBound` is the same function in `Sb_get_bound_no_shift` and in `Sf` (= `Impl`):
`tshift`, `shift`, `shiftTyp`, `tsubst`, `subst`, `substTyp`, `fromMaybe`, `pstep`, `getVar`.
`wfTyp` and `wfEnv` call `getBound` only through `isSome`, which the mutation keeps, so they are the
same too. `promoteTVar`, `subCheck`, `getTyp`, `typeCheck` read the bound and differ.
-/

namespace SystemF.Claims.get_bound_no_shift
open SystemF Typ Term Env

namespace Sb
export SystemF.Sb_get_bound_no_shift (tshift shift shiftTyp tsubst subst substTyp fromMaybe pstep
  getVar getBound wfTyp wfEnv promoteTVar subCheck getTyp typeCheck)
end Sb

/-- Close `(match a with ...) = (match a with ...)` where the two sides use the two modules' own
(equal) matchers: split both and simplify. -/
local macro "matchers" : tactic => `(tactic| ((repeat' split) <;> simp_all))

theorem tshift_eq : Sb.tshift = Sf.tshift := by
  funext x ty
  induction ty generalizing x <;>
    simp [Sb_get_bound_no_shift.tshift, Impl.tshift, *]

theorem shift_eq : Sb.shift = Sf.shift := by
  funext x t
  induction t generalizing x <;>
    simp [Sb_get_bound_no_shift.shift, Impl.shift, *]

theorem shiftTyp_eq : Sb.shiftTyp = Sf.shiftTyp := by
  funext x t
  induction t generalizing x <;>
    simp [Sb_get_bound_no_shift.shiftTyp, Impl.shiftTyp, tshift_eq, *]

theorem tsubst_eq : Sb.tsubst = Sf.tsubst := by
  funext ty x ty'
  induction ty generalizing x ty' <;>
    simp [Sb_get_bound_no_shift.tsubst, Impl.tsubst, tshift_eq, *]

theorem subst_eq : Sb.subst = Sf.subst := by
  funext t x t'
  induction t generalizing x t' <;>
    simp [Sb_get_bound_no_shift.subst, Impl.subst, shift_eq, shiftTyp_eq, *]

theorem substTyp_eq : Sb.substTyp = Sf.substTyp := by
  funext t x ty
  induction t generalizing x ty <;>
    simp [Sb_get_bound_no_shift.substTyp, Impl.substTyp, tsubst_eq, tshift_eq, *]

theorem fromMaybe_eq {α : Type} : @Sb.fromMaybe α = @Sf.fromMaybe α := by
  funext a o; cases o <;> rfl

theorem bind_abs_inj {o1 o2 : Option Term} {a : Typ}
    (h : (o1.bind fun t => some (Abs a t)) = o2.bind fun t => some (Abs a t)) : o1 = o2 := by
  cases o1 <;> cases o2 <;> simp_all

theorem bind_tabs_inj {o1 o2 : Option Term} {a : Typ}
    (h : (o1.bind fun t => some (TAbs a t)) = o2.bind fun t => some (TAbs a t)) : o1 = o2 := by
  cases o1 <;> cases o2 <;> simp_all

/-- `pstep` does not call `getBound`: the buggy step is the base step on every term. -/
theorem pstep_eq : Sb.pstep = Sf.pstep := by
  funext t
  induction t with
  | Var _ => rfl
  | Abs ty b ih => rw [Sb_get_bound_no_shift.pstep.eq_1, Impl.pstep.eq_1, ih]
  | TAbs ty b ih => rw [Sb_get_bound_no_shift.pstep.eq_4, Impl.pstep.eq_4, ih]
  | App t1 t2 ih1 ih2 =>
    by_cases habs : ∃ a b, t1 = Abs a b
    · obtain ⟨a, b, rfl⟩ := habs
      have hb : Sb.pstep b = Sf.pstep b := by
        rw [Sb_get_bound_no_shift.pstep.eq_1, Impl.pstep.eq_1] at ih1
        exact bind_abs_inj ih1
      rw [Sb_get_bound_no_shift.pstep.eq_2, Impl.pstep.eq_2, hb, ih2, subst_eq, fromMaybe_eq]
    · have hne : ∀ a b, t1 = Abs a b → False := fun a b hab => habs ⟨a, b, hab⟩
      rw [Sb_get_bound_no_shift.pstep.eq_3 _ _ hne, Impl.pstep.eq_3 _ _ hne, ih1, ih2, fromMaybe_eq]
      cases Sf.pstep t1 <;> cases Sf.pstep t2 <;> rfl
  | TApp t ty ih =>
    by_cases habs : ∃ a b, t = TAbs a b
    · obtain ⟨a, b, rfl⟩ := habs
      have hb : Sb.pstep b = Sf.pstep b := by
        rw [Sb_get_bound_no_shift.pstep.eq_4, Impl.pstep.eq_4] at ih
        exact bind_tabs_inj ih
      rw [Sb_get_bound_no_shift.pstep.eq_5, Impl.pstep.eq_5, hb, fromMaybe_eq, substTyp_eq]
    · have hne : ∀ a b, t = TAbs a b → False := fun a b hab => habs ⟨a, b, hab⟩
      rw [Sb_get_bound_no_shift.pstep.eq_6 _ _ hne, Impl.pstep.eq_6 _ _ hne, ih]

theorem getVar_eq : Sb.getVar = Sf.getVar := by
  funext e x
  induction e generalizing x with
  | Empty => rfl
  | EVar e ty ih => cases x <;> simp [Sb_get_bound_no_shift.getVar, Impl.getVar, ih]
  | EBound e ty ih => simp [Sb_get_bound_no_shift.getVar, Impl.getVar, tshift_eq, ih] <;> matchers

/-- The mutation keeps whether a bound exists. -/
theorem getBound_isSome_eq (e : Env) (x : Nat) :
    (Sb.getBound e x).isSome = (Sf.getBound e x).isSome := by
  induction e generalizing x with
  | Empty => rfl
  | EVar e ty ih => exact ih x
  | EBound e ty ih =>
    simp only [Sb_get_bound_no_shift.getBound, Impl.getBound]
    by_cases hx : x = 0
    · simp [hx]
    · simp only [hx, ite_false, ih (x - 1)]
      cases Sf.getBound e (x - 1) <;> rfl

theorem wfTyp_eq : Sb.wfTyp = Sf.wfTyp := by
  funext e ty
  induction ty generalizing e with
  | TVar x =>
    have := getBound_isSome_eq e x
    simp only [Sb_get_bound_no_shift.wfTyp, Impl.wfTyp]
    cases h1 : Sb.getBound e x <;> cases h2 : Sf.getBound e x <;> simp_all
  | _ => simp [Sb_get_bound_no_shift.wfTyp, Impl.wfTyp, *]

theorem wfEnv_eq : Sb.wfEnv = Sf.wfEnv := by
  funext e
  induction e <;> simp [Sb_get_bound_no_shift.wfEnv, Impl.wfEnv, wfTyp_eq, *]

end SystemF.Claims.get_bound_no_shift
