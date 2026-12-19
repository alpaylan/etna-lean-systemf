import EtnaLean.SystemF.Variants.Sb_subst_var_no_decr
import EtnaLean.SystemF.Variants.Sf
/-!
# SystemF/subst_var_no_decr: the buggy code's checker is the base checker

The mutant changes only the `Var` case of `subst`. The type checker (`getVar`, `getBound`,
`wfTyp`, `wfEnv`, `promoteTVar`, `subCheck`, `getTyp`, `typeCheck`) calls `tshift` and `tsubst`
but never `subst`, so `Sb_subst_var_no_decr`'s checker is `Impl`'s (= `Sf`'s). The generated copies
are textually the base code; each equality is by induction following the definition. `shift`,
`shiftTyp`, `substTyp` and `fromMaybe` are bridged too, for the footprint in `Claims.lean`.
-/

namespace SystemF.Claims.subst_var_no_decr
open SystemF


/-- Finish one unfolded case: `rfl`, or `split` an `if` whose `Decidable` instance still names the
copy's function (`simp` does not rewrite instance arguments). -/
macro "bridge_close" : tactic => `(tactic| first | rfl | (split <;> simp_all))

theorem tshift_eq : Sb_subst_var_no_decr.tshift = Impl.tshift := by
  funext x ty
  induction ty generalizing x <;> simp only [Sb_subst_var_no_decr.tshift, Impl.tshift, *]

theorem tsubst_eq : Sb_subst_var_no_decr.tsubst = Impl.tsubst := by
  funext ty x P
  induction ty generalizing x P <;>
    simp only [Sb_subst_var_no_decr.tsubst, Impl.tsubst, tshift_eq, *]

theorem shift_eq : Sb_subst_var_no_decr.shift = Impl.shift := by
  funext x t
  induction t generalizing x <;> simp only [Sb_subst_var_no_decr.shift, Impl.shift, *]

theorem shiftTyp_eq : Sb_subst_var_no_decr.shiftTyp = Impl.shiftTyp := by
  funext x t
  induction t generalizing x <;>
    simp only [Sb_subst_var_no_decr.shiftTyp, Impl.shiftTyp, tshift_eq, *]

theorem substTyp_eq : Sb_subst_var_no_decr.substTyp = Impl.substTyp := by
  funext t x P
  induction t generalizing x P <;>
    simp only [Sb_subst_var_no_decr.substTyp, Impl.substTyp, tshift_eq, tsubst_eq, *]

theorem fromMaybe_eq {α : Type} : @Sb_subst_var_no_decr.fromMaybe α = @Impl.fromMaybe α := by
  funext a o
  cases o <;> rfl

theorem getVar_eq : Sb_subst_var_no_decr.getVar = Impl.getVar := by
  funext e x
  induction e generalizing x with
  | Empty => rfl
  | EVar e T ih => cases x <;> simp only [Sb_subst_var_no_decr.getVar, Impl.getVar, ih]
  | EBound e T ih =>
    simp only [Sb_subst_var_no_decr.getVar, Impl.getVar, ih, tshift_eq]
    bridge_close

theorem getBound_eq : Sb_subst_var_no_decr.getBound = Impl.getBound := by
  funext e x
  induction e generalizing x with
  | Empty => rfl
  | EVar e T ih => simp only [Sb_subst_var_no_decr.getBound, Impl.getBound, ih]
  | EBound e T ih =>
    simp only [Sb_subst_var_no_decr.getBound, Impl.getBound, ih, tshift_eq]
    bridge_close

theorem wfTyp_eq : Sb_subst_var_no_decr.wfTyp = Impl.wfTyp := by
  funext e ty
  induction ty generalizing e <;>
    simp only [Sb_subst_var_no_decr.wfTyp, Impl.wfTyp, getBound_eq, *] <;> bridge_close

theorem wfEnv_eq : Sb_subst_var_no_decr.wfEnv = Impl.wfEnv := by
  funext e
  induction e <;> simp only [Sb_subst_var_no_decr.wfEnv, Impl.wfEnv, wfTyp_eq, *]

/-! `promoteTVar`, `subCheck`, `getTyp` and `typeCheck` recurse on a variable (fuel or term), so
`rfl` cannot unfold them at the top: one unfolding per constructor, then `rfl` (or `split` where
an `if` keeps the copy's `Decidable` instance, which `simp` does not rewrite). -/

theorem promoteTVar_eq : Sb_subst_var_no_decr.promoteTVar = Impl.promoteTVar := by
  funext n e ty
  induction n generalizing ty with
  | zero => rfl
  | succ n ih =>
    cases ty <;> simp only [Sb_subst_var_no_decr.promoteTVar, Impl.promoteTVar, getBound_eq,
      wfEnv_eq, wfTyp_eq, ih] <;> bridge_close

theorem subCheck_eq : Sb_subst_var_no_decr.subCheck = Impl.subCheck := by
  funext n e S T
  induction n generalizing e S T with
  | zero => rfl
  | succ n ih =>
    cases S <;> cases T <;> simp only [Sb_subst_var_no_decr.subCheck, Impl.subCheck, getBound_eq,
      wfEnv_eq, wfTyp_eq, ih] <;> bridge_close

theorem getTyp_eq : Sb_subst_var_no_decr.getTyp = Impl.getTyp := by
  funext n e t
  induction t generalizing e <;>
    simp only [Sb_subst_var_no_decr.getTyp, Impl.getTyp, wfEnv_eq, getVar_eq, promoteTVar_eq,
      subCheck_eq, tsubst_eq, *] <;> bridge_close

theorem typeCheck_eq : Sb_subst_var_no_decr.typeCheck = Impl.typeCheck := by
  funext e t T
  simp only [Sb_subst_var_no_decr.typeCheck, Impl.typeCheck, getTyp_eq, subCheck_eq]
  bridge_close

end SystemF.Claims.subst_var_no_decr
