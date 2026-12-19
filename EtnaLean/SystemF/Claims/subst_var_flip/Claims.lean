import EtnaLean.SystemF.Claims.subst_var_flip.BugSoundness
import EtnaLean.SystemF.Claims.subst_var_flip.FixCorrectness
import EtnaLean.SystemF.Claims.subst_var_flip.FixSoundness
/-!
# SystemF/subst_var_flip: the claims

`Sb` is `SystemF.Sb_subst_var_flip`, `Sf` is `SystemF.Sf` (= `SystemF.Impl`). The mutation flips the
`Var` case of `subst` (step only; the checker never calls `subst`). See `CLAIMS.md`.

* BS: PROVED (`bug_soundness`, `BugSoundness.lean`; definitions only, no `Lib`).
* FC as written: REFUTED by fuel (`fix_correctness_refuted`); FC modulo fuel and under a fuel
  hypothesis: RESTRICTED, for every input (`fix_correctness_mod_fuel`,
  `fix_correctness_of_fuel_stable`; `FixCorrectness.lean`).
* FS-step: REFUTED (`fix_soundness_step_refuted`); FS-checker: PROVED, trivially
  (`fix_soundness_checker`); FS: REFUTED (`fix_soundness_refuted`); quantification in
  `FixSoundness.lean`.
-/

namespace SystemF.Claims.subst_var_flip

theorem claim_BS : ∀ x, Valid x → member x = true → ¬ P x := bug_soundness

theorem claim_FC_as_written_refuted : ∃ x, Valid x ∧ member x = true ∧ ¬ Pf x :=
  fix_correctness_refuted

theorem claim_FC_mod_fuel : ∀ x, Valid x → member x = true → ∀ ty t',
    Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
    ∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true :=
  fun x hv hm ty t' => fix_correctness_mod_fuel x hv hm ty t'

theorem claim_FS_step_refuted :
    ∃ x, Valid x ∧ member x = false ∧ Sb_subst_var_flip.pstep x.t ≠ Sf.pstep x.t :=
  fix_soundness_step_refuted

theorem claim_FS_checker : ∀ x, Valid x → member x = false →
    Sb_subst_var_flip.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  fix_soundness_checker

theorem claim_FS_refuted :
    ¬ ∀ x, Valid x → member x = false →
      Sb_subst_var_flip.pstep x.t = Sf.pstep x.t ∧
        Sb_subst_var_flip.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  fix_soundness_refuted

/-- b ⊆ ¬r for the step footprint `r x := Sb.pstep x.t = Sf.pstep x.t`. -/
theorem claim_member_step_differs : ∀ x, Valid x → member x = true →
    Sb_subst_var_flip.pstep x.t ≠ Sf.pstep x.t :=
  FS.member_step_differs

end SystemF.Claims.subst_var_flip
