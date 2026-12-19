import EtnaLean.SystemF.Claims.tsubst_tvar_no_shift.BS
import EtnaLean.SystemF.Claims.tsubst_tvar_no_shift.FC
import EtnaLean.SystemF.Claims.tsubst_tvar_no_shift.FS
/-!
# SystemF/tsubst_tvar_no_shift: the claims, as stated

Proofs: `BS.lean` (bug soundness), `FC.lean` (fix correctness), `FS.lean` (fix soundness and its
quantification), `Bridge.lean` (the helpers the mutation leaves unchanged). Report: `CLAIMS.md`.
-/

namespace SystemF.Claims.tsubst_tvar_no_shift
open SystemF Typ Term Env

/-- **BS: PROVED.** -/
theorem BS : ∀ x, Valid x → member x = true → ¬ P x := bug_soundness

/-- **FC as written: REFUTED** (by fuel, `fcWitness`). -/
theorem FC_refuted : ¬ ∀ x, Valid x → member x = true → Pf x := fun h =>
  fix_correctness_refuted.2.2 (h fcWitness fix_correctness_refuted.1 fix_correctness_refuted.2.1)

/-- **FC modulo fuel: RESTRICTED** (b plays no role; `Lib.pstep_preserves_mod_fuel`). -/
theorem FC_mod_fuel : ∀ x, Valid x → member x = true → ∀ ty t',
    Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
    ∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true :=
  fun x hv hm ty t' => fix_correctness_mod_fuel x hv hm ty t'

/-- **FS-step: REFUTED** (`fsStepWitness`). -/
theorem FS_step_refuted : ¬ ∀ x, Valid x → member x = false → Sb.pstep x.t = Sf.pstep x.t :=
  fun h => fs_step_refuted.2.2 (h fsStepWitness fs_step_refuted.1 fs_step_refuted.2.1)

/-- **FS-checker: REFUTED** (`fsCheckerWitness`). -/
theorem FS_checker_refuted :
    ¬ ∀ x, Valid x → member x = false → Sb.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  fun h => fs_checker_refuted.2.2 (h fsCheckerWitness fs_checker_refuted.1 fs_checker_refuted.2.1)

/-- **FS (conjunction): REFUTED.** -/
theorem FS_refuted : ¬ ∀ x, Valid x → member x = false →
    Sb.pstep x.t = Sf.pstep x.t ∧ Sb.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t := by
  intro h
  obtain ⟨x, hv, hm, hne⟩ := fs_refuted
  exact hne (h x hv hm)

/-- **FS quantified: RESTRICTED** to closed annotations, with the factoring (P = Pf there) and
b ⊆ ¬annotsClosed. -/
theorem FS_restricted : ∀ x, Valid x → member x = false → annotsClosed x.t = true →
    (Sb.pstep x.t = Sf.pstep x.t ∧ Sb.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t) ∧
    (P x ↔ Pf x) :=
  fun x _ _ h => ⟨fs_of_annotsClosed x h, P_iff_Pf_of_annotsClosed x h⟩

theorem member_sub_annotsOpen : ∀ x, member x = true → annotsClosed x.t = false :=
  annotsClosed_of_member

end SystemF.Claims.tsubst_tvar_no_shift
