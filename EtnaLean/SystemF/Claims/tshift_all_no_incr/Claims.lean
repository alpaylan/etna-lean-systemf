import EtnaLean.SystemF.Claims.tshift_all_no_incr.BS
import EtnaLean.SystemF.Claims.tshift_all_no_incr.FS
import EtnaLean.SystemF.Claims.tshift_all_no_incr.FC
/-!
# SystemF/tshift_all_no_incr: the claims

Sb is `SystemF.Sb_tshift_all_no_incr`, Sf is `SystemF.Sf` (= `SystemF.Impl`). See `CLAIMS.md`.

* BS: PROVED (`claim_BS`, proof in `BS.lean` on `Shape.lean` / `Chain.lean`).
* FC as written: REFUTED by fuel (`claim_FC_as_written_refuted`); FC modulo fuel: RESTRICTED
  (`claim_FC_mod_fuel`, b plays no role); FC under a fuel hypothesis: RESTRICTED
  (`claim_FC_under_fuel`). Proofs in `FC.lean`.
* FS-step, FS-checker, FS: REFUTED (`claim_FS_step_refuted`, `claim_FS_checker_refuted`,
  `claim_FS_refuted`); quantified by the sound, non-exact footprint "no `All` in any annotation"
  (`claim_FS_of_annotFree`, factoring `claim_P_iff_Pf_of_annotFree`, `claim_annotFree_not_exact`,
  `claim_member_not_annotFree`). Proofs in `FS.lean`.
-/

namespace SystemF.Claims.tshift_all_no_incr
open SystemF

theorem claim_BS : ∀ x : Input, Valid x → member x = true → ¬ P x := bs

theorem claim_FC_as_written_refuted :
    ∃ x : Input, Valid x ∧ member x = true ∧ ¬ Pf x :=
  ⟨⟨fcWitness 999⟩, fc_as_written_refuted⟩

theorem claim_FC_mod_fuel : ∀ x : Input, Valid x → member x = true → ∀ ty t',
    Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
    ∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true := fc_mod_fuel

theorem claim_FC_under_fuel : ∀ x : Input, Valid x → member x = true → FuelSuffices x → Pf x :=
  fc_under_fuel

theorem claim_FS_step_refuted :
    ∃ x : Input, Valid x ∧ member x = false ∧ Sb_tshift_all_no_incr.pstep x.t ≠ Sf.pstep x.t :=
  ⟨⟨fsWitness⟩, fs_step_refuted⟩

theorem claim_FS_checker_refuted :
    ∃ x : Input, Valid x ∧ member x = false ∧
      Sb_tshift_all_no_incr.getTyp 40 .Empty x.t ≠ Sf.getTyp 40 .Empty x.t :=
  ⟨⟨fsWitness⟩, fs_checker_refuted⟩

theorem claim_FS_refuted : ∃ x : Input, Valid x ∧ member x = false ∧
    ¬ (Sb_tshift_all_no_incr.pstep x.t = Sf.pstep x.t ∧
      Sb_tshift_all_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t) := fs_refuted

theorem claim_FS_of_annotFree : ∀ x : Input, annotFree x.t = true →
    Sb_tshift_all_no_incr.pstep x.t = Sf.pstep x.t ∧
      Sb_tshift_all_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t := fs_of_annotFree

theorem claim_P_iff_Pf_of_annotFree : ∀ x : Input, annotFree x.t = true → (P x ↔ Pf x) :=
  P_iff_Pf_of_annotFree

theorem claim_annotFree_not_exact : ∃ x : Input, Valid x ∧ annotFree x.t = false ∧
    Sb_tshift_all_no_incr.pstep x.t = Sf.pstep x.t ∧
      Sb_tshift_all_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  ⟨⟨_⟩, annotFree_not_exact⟩

theorem claim_member_not_annotFree : ∀ x : Input, member x = true → annotFree x.t = false :=
  member_not_annotFree

end SystemF.Claims.tshift_all_no_incr
