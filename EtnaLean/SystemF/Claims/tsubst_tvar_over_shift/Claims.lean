import EtnaLean.SystemF.Claims.tsubst_tvar_over_shift.BS
import EtnaLean.SystemF.Claims.tsubst_tvar_over_shift.FS
import EtnaLean.SystemF.Claims.tsubst_tvar_over_shift.FC
/-!
# SystemF/tsubst_tvar_over_shift: the claims

Sb is `SystemF.Sb_tsubst_tvar_over_shift`, Sf is `SystemF.Sf` (= `SystemF.Impl`). See `CLAIMS.md`.

* BS: PROVED (`claim_BS`; proof in `BS.lean`, on `Agree`, `Witnessed`, `Exact`, `Family2`).
* FC as written: REFUTED by fuel (`claim_FC_as_written_refuted`); FC modulo fuel: RESTRICTED
  (`claim_FC_mod_fuel`, b plays no role); FC under a fuel hypothesis: RESTRICTED
  (`claim_FC_under_fuel`). Proofs in `FC.lean`.
* FS-step, FS-checker, FS: REFUTED (`claim_FS_step_refuted`, `claim_FS_checker_refuted`,
  `claim_FS_refuted`); quantified by the sound, non-exact footprint "no `TApp` node"
  (`claim_FS_of_noTApp`, factoring `claim_P_iff_Pf_of_noTApp`, `claim_noTApp_not_exact`,
  `claim_member_hasTApp`). Proofs in `FS.lean`.
-/

namespace SystemF.Claims.tsubst_tvar_over_shift
open SystemF

theorem claim_BS : ∀ x : Input, Valid x → member x = true → ¬ P x := bs

theorem claim_FC_as_written_refuted : ∃ x : Input, Valid x ∧ member x = true ∧ ¬ Pf x :=
  ⟨⟨fcWitness 997⟩, fc_as_written_refuted⟩

theorem claim_FC_mod_fuel : ∀ x : Input, Valid x → member x = true → ∀ ty t',
    Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
    ∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true := fc_mod_fuel

theorem claim_FC_under_fuel : ∀ x : Input, Valid x → member x = true → FuelSuffices x → Pf x :=
  fc_under_fuel

theorem claim_FS_step_refuted :
    ∃ x : Input, Valid x ∧ member x = false ∧ Sb_tsubst_tvar_over_shift.pstep x.t ≠ Sf.pstep x.t :=
  ⟨⟨fsWitness⟩, fs_step_refuted⟩

theorem claim_FS_checker_refuted :
    ∃ x : Input, Valid x ∧ member x = false ∧
      Sb_tsubst_tvar_over_shift.getTyp 40 .Empty x.t ≠ Sf.getTyp 40 .Empty x.t :=
  ⟨⟨fsWitness⟩, fs_checker_refuted⟩

theorem claim_FS_refuted : ∃ x : Input, Valid x ∧ member x = false ∧
    ¬ (Sb_tsubst_tvar_over_shift.pstep x.t = Sf.pstep x.t ∧
      Sb_tsubst_tvar_over_shift.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t) := fs_refuted

theorem claim_FS_of_noTApp : ∀ x : Input, noTApp x.t = true →
    Sb_tsubst_tvar_over_shift.pstep x.t = Sf.pstep x.t ∧
      Sb_tsubst_tvar_over_shift.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t := fs_of_noTApp

theorem claim_P_iff_Pf_of_noTApp : ∀ x : Input, noTApp x.t = true → (P x ↔ Pf x) :=
  P_iff_Pf_of_noTApp

theorem claim_noTApp_not_exact : ∃ x : Input, Valid x ∧ noTApp x.t = false ∧
    Sb_tsubst_tvar_over_shift.pstep x.t = Sf.pstep x.t ∧
      Sb_tsubst_tvar_over_shift.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  ⟨⟨agreeWitness⟩, noTApp_not_exact⟩

theorem claim_member_hasTApp : ∀ x : Input, member x = true → noTApp x.t = false := member_hasTApp

end SystemF.Claims.tsubst_tvar_over_shift
