import EtnaLean.SystemF.Claims.get_bound_no_shift.BS
import EtnaLean.SystemF.Claims.get_bound_no_shift.FC
import EtnaLean.SystemF.Claims.get_bound_no_shift.FS
/-!
# SystemF/get_bound_no_shift: the claims, as stated

Proofs: `BS.lean` (bug soundness), `FC.lean` (fix correctness), `FS.lean` (fix soundness and its
quantification), `Bridge.lean` (the helpers the mutation leaves unchanged). Report: `CLAIMS.md`.
-/

namespace SystemF.Claims.get_bound_no_shift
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

/-- **FS-step: PROVED, trivially** (holds for every input: `pstep` does not call `getBound`). -/
theorem FS_step : ∀ x, Valid x → member x = false → Sb.pstep x.t = Sf.pstep x.t :=
  fun x _ _ => fs_step x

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

/-- **FS quantified: RESTRICTED** to closed bounds, with the factoring (P = Pf there). -/
theorem FS_restricted : ∀ x, Valid x → member x = false → boundsClosed x.t = true →
    (Sb.pstep x.t = Sf.pstep x.t ∧ Sb.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t) ∧
    (P x ↔ Pf x) :=
  fun x _ _ h => ⟨fs_of_boundsClosed x h, P_iff_Pf_of_boundsClosed x h⟩

/-- **b ⊆ ¬r.** -/
theorem member_sub_boundsOpen : ∀ x, member x = true → boundsClosed x.t = false :=
  boundsClosed_of_member

end SystemF.Claims.get_bound_no_shift
