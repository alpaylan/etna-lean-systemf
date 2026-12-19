import EtnaLean.SystemF.Claims.shift_var_no_incr.BS
import EtnaLean.SystemF.Claims.shift_var_no_incr.FC
import EtnaLean.SystemF.Claims.shift_var_no_incr.FS
/-!
# SystemF/shift_var_no_incr: the claims

The statements, each pointing to its proof (`BS.lean`, `FC.lean`, `FS.lean`; the checker bridge
`Bridge.lean`). See `CLAIMS.md` for the report.
-/

namespace SystemF.Claims.shift_var_no_incr
open SystemF

/-- **BS: PROVED.** -/
theorem claim_BS : ∀ x, Valid x → member x = true → ¬ P x := bug_soundness

/-- **FC as written: REFUTED** (by fuel; `fcWitness` has a `deepArr 999` annotation). -/
theorem claim_FC_as_written_refuted : ∃ x, Valid x ∧ member x = true ∧ ¬ Pf x :=
  ⟨fcWitness, fc_as_written_refuted⟩

/-- **FC modulo fuel: RESTRICTED** (`Lib.pstep_preserves_mod_fuel`; b plays no role). -/
theorem claim_FC_mod_fuel : ∀ x, Valid x → member x = true → ∀ ty t',
    Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
    ∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true := fc_mod_fuel

/-- **FC under a fuel hypothesis: RESTRICTED** (fuel 1000 suffices whenever all large fuels do). -/
theorem claim_FC_fuel_hyp : ∀ x, Valid x → member x = true →
    (∀ ty t', Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
      (∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true) →
      Lib.typeCheckN 1000 .Empty t' ty = true) → Pf x := fc_of_fuel_1000_suffices

/-- **FS-step: REFUTED.** -/
theorem claim_FS_step_refuted :
    ∃ x, Valid x ∧ member x = false ∧ Sb_shift_var_no_incr.pstep x.t ≠ Sf.pstep x.t :=
  ⟨fsWitness, fs_step_refuted⟩

/-- **FS-checker: PROVED** (trivially: holds for every input). -/
theorem claim_FS_checker : ∀ x, Valid x → member x = false →
    Sb_shift_var_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t := fs_checker

/-- **FS (conjunction): REFUTED.** -/
theorem claim_FS_refuted : ¬ ∀ x : Input, Valid x → member x = false →
    Sb_shift_var_no_incr.pstep x.t = Sf.pstep x.t ∧
      Sb_shift_var_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t := fs_refuted

/-! ## FS quantified -/

/-- Factoring: P reads the buggy code only through `pstep`. -/
theorem claim_P_factoring (x : Input) :
    P x ↔ Etna.Holds (match Sf.getTyp 40 .Empty x.t with
      | none => none
      | some ty => some (SpecLib.mtypeCheck (Sb_shift_var_no_incr.pstep x.t) ty)) := P_iff x

/-- Sufficient input condition: closed β-redex arguments give `Sb x = Sf x`. -/
theorem claim_S_eq_of_redexArgsClosed : ∀ x : Input, redexArgsClosed x.t = true →
    Sb_shift_var_no_incr.pstep x.t = Sf.pstep x.t ∧
      Sb_shift_var_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  S_eq_of_redexArgsClosed

/-- b lies inside the difference set (valid inputs). -/
theorem claim_member_S_ne : ∀ x, Valid x → member x = true →
    Sb_shift_var_no_incr.pstep x.t ≠ Sf.pstep x.t := member_pstep_ne

end SystemF.Claims.shift_var_no_incr
