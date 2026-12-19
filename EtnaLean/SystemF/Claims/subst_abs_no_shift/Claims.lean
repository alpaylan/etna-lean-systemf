import EtnaLean.SystemF.Claims.subst_abs_no_shift.BS
import EtnaLean.SystemF.Claims.subst_abs_no_shift.FC
import EtnaLean.SystemF.Claims.subst_abs_no_shift.FS
/-!
# SystemF/subst_abs_no_shift: the claims

Sb is `SystemF.Sb_subst_abs_no_shift`, Sf is `SystemF.Sf`. The mutation touches only the step
(`subst`'s `Abs` case); the checker is unchanged (`Bridge`). See `CLAIMS.md`.

| claim | status | theorem |
|---|---|---|
| BS | PROVED | `bs` (`BS.lean`) |
| FC as written | REFUTED (fuel) | `fc_as_written_refuted` (`FC.lean`) |
| FC modulo fuel | RESTRICTED | `fc_mod_fuel` (`FC.lean`, from `Lib.pstep_preserves_mod_fuel`) |
| FS-step | REFUTED | `fs_step_refuted` (`FS.lean`) |
| FS-checker | PROVED (trivial: checker untouched) | `fs_checker` (`FS.lean`) |
| FS | REFUTED | `fs_refuted` (`FS.lean`) |
| FS quantified | one-sided footprint `redexArgsClosed` | `fs_quantified`, `P_factor`, `P_iff_Pf_of_redexArgsClosed` |
-/

namespace SystemF.Claims.subst_abs_no_shift
open SystemF Typ Term

/-- **BS (PROVED)**. -/
theorem bs : ∀ x, Valid x → member x = true → ¬ P x := BS.bug_soundness

/-- **FC as written (REFUTED by fuel)**. -/
theorem fc_as_written_refuted : ∃ x, Valid x ∧ member x = true ∧ ¬ Pf x :=
  ⟨FC.fcWitness 999, FC.fc_refuted⟩

/-- **FC modulo fuel (RESTRICTED)**; holds for every input, b plays no role. -/
theorem fc_mod_fuel : ∀ x, Valid x → member x = true → ∀ ty t',
    Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
    ∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true := FC.fc_mod_fuel

/-- **FS-step (REFUTED)**. -/
theorem fs_step_refuted : ∃ x, Valid x ∧ member x = false ∧
    Sb_subst_abs_no_shift.pstep x.t ≠ Sf.pstep x.t :=
  ⟨FS.fsStepWitness, FS.fs_step_refuted⟩

/-- **FS-checker (PROVED, trivial)**: for every input, not only non-members. -/
theorem fs_checker : ∀ x, Valid x → member x = false →
    Sb_subst_abs_no_shift.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  fun x _ _ => FS.fs_checker x

/-- **FS (REFUTED)**. -/
theorem fs_refuted : ¬ ∀ x, Valid x → member x = false →
    Sb_subst_abs_no_shift.pstep x.t = Sf.pstep x.t ∧
      Sb_subst_abs_no_shift.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t := FS.fs_refuted

/-- **FS quantified**: on inputs whose β-redex arguments have no free term variables the composite
agrees and P is Pf; members all lie outside that set. -/
theorem fs_quantified :
    (∀ x, FS.redexArgsClosed x.t = true →
      Sb_subst_abs_no_shift.pstep x.t = Sf.pstep x.t ∧
        Sb_subst_abs_no_shift.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t ∧ (P x ↔ Pf x)) ∧
    (∀ x, member x = true → FS.redexArgsClosed x.t = false) :=
  ⟨fun x h => ⟨(FS.fs_of_redexArgsClosed x h).1, (FS.fs_of_redexArgsClosed x h).2,
      FS.P_iff_Pf_of_redexArgsClosed x h⟩,
    FS.redexArgsClosed_of_member⟩

end SystemF.Claims.subst_abs_no_shift
