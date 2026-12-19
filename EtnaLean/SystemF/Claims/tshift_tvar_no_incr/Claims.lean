import EtnaLean.SystemF.Claims.tshift_tvar_no_incr.BS
import EtnaLean.SystemF.Claims.tshift_tvar_no_incr.FC
import EtnaLean.SystemF.Claims.tshift_tvar_no_incr.FS
/-!
# SystemF/tshift_tvar_no_incr: the claims, as stated

Proofs: `Leaf.lean` (the buggy `tshift` is the identity; failing leaf comparisons), `BS.lean`
(bug soundness), `FC.lean` (fix correctness), `FS.lean` (fix soundness and its quantification).
Report: `CLAIMS.md`.
-/

namespace SystemF.Claims.tshift_tvar_no_incr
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

/-- **FC under a fuel hypothesis: RESTRICTED** (fuel 1000 already gives the reduct check's limit
verdict; b plays no role). -/
theorem FC_fuel_saturated : ∀ x, Valid x → member x = true →
    (∀ ty t', Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
      ∀ n, 1000 ≤ n → Lib.typeCheckN n .Empty t' ty = Lib.typeCheckN 1000 .Empty t' ty) →
    Pf x :=
  fix_correctness_fuel_saturated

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

/-- **FS quantified: RESTRICTED** to `annotsGood` (closed annotations with closed bounds), with the
factoring (P = Pf there, reduct check included). `Valid` and `member x = false` are not needed. -/
theorem FS_restricted : ∀ x, Valid x → member x = false → annotsGood x.t = true →
    (Sb.pstep x.t = Sf.pstep x.t ∧ Sb.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t) ∧
    (P x ↔ Pf x) :=
  fun x _ _ h => ⟨fs_of_annotsGood x h, P_iff_Pf_of_annotsGood x h⟩

/-- b ⊆ ¬annotsGood. -/
theorem member_sub_annotsBad : ∀ x, member x = true → annotsGood x.t = false :=
  annotsGood_false_of_member

end SystemF.Claims.tshift_tvar_no_incr
