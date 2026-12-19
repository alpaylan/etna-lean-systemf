import EtnaLean.SystemF.Claims.tshift_tvar_all.BS
import EtnaLean.SystemF.Claims.tshift_tvar_all.FC
import EtnaLean.SystemF.Claims.tshift_tvar_all.FS
/-!
# SystemF/tshift_tvar_all: the claims, as stated

Proofs: `Basic.lean` (the buggy `tshift` is `bump 1`; `pstep` equations), `BSAC.lean` / `BSB.lean`
/ `BS.lean` (bug soundness), `FC.lean` (fix correctness), `FSAgree.lean` / `FS.lean` (fix
soundness and its quantification). `Sf` exports `Impl`, so no Sf/Impl bridge is needed. Report:
`CLAIMS.md`.
-/

namespace SystemF.Claims.tshift_tvar_all
open SystemF Typ Term Env

/-- **BS: PROVED.** -/
theorem claim_BS : ∀ x, Valid x → member x = true → ¬ P x := bug_soundness

/-- **FC as written: REFUTED** (by fuel, `fcWitness`). -/
theorem claim_FC_as_written_refuted : ¬ ∀ x, Valid x → member x = true → Pf x := fun h =>
  fix_correctness_refuted.2.2 (h fcWitness fix_correctness_refuted.1 fix_correctness_refuted.2.1)

/-- **FC modulo fuel: RESTRICTED** (`Lib.pstep_preserves_mod_fuel`; b plays no role). -/
theorem claim_FC_mod_fuel : ∀ x, Valid x → member x = true → ∀ ty t',
    Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
    ∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true :=
  fix_correctness_mod_fuel

/-- **FC under a fuel hypothesis: RESTRICTED** (fuel 1000 already gives the final verdict). -/
theorem claim_FC_fuel_hyp : ∀ x, Valid x → member x = true →
    (∀ ty t', Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
      ∀ n, 1000 ≤ n → Lib.typeCheckN n .Empty t' ty = Lib.typeCheckN 1000 .Empty t' ty) → Pf x :=
  fix_correctness_of_fuel_stable

/-- **FS-step: REFUTED** (`fsStepWitness`). -/
theorem claim_FS_step_refuted :
    ¬ ∀ x, Valid x → member x = false → Sb.pstep x.t = Sf.pstep x.t := fun h =>
  fsStepWitness_facts.2.2 (h _ fsStepWitness_facts.1 fsStepWitness_facts.2.1)

/-- **FS-checker: REFUTED** (`fsCheckerWitness`). -/
theorem claim_FS_checker_refuted :
    ¬ ∀ x, Valid x → member x = false → Sb.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  fun h => fsCheckerWitness_facts.2.2 (h _ fsCheckerWitness_facts.1 fsCheckerWitness_facts.2.1)

/-- **FS (conjunction): REFUTED** (by the FS-checker witness). -/
theorem claim_FS_refuted : ¬ ∀ x, Valid x → member x = false →
    Sb.pstep x.t = Sf.pstep x.t ∧ Sb.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  fun h => claim_FS_checker_refuted fun x hv hm => (h x hv hm).2

/-- **FS quantified: RESTRICTED** to `shiftSafe` (a pure input condition): the pair agrees and
P is Pf there (factoring through the variant's own reduct check). `Valid` and `¬b` are not even
needed. -/
theorem claim_FS_restricted : ∀ x, Valid x → member x = false → shiftSafe x.t = true →
    (Sb.pstep x.t = Sf.pstep x.t ∧ Sb.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t) ∧
    (P x ↔ Pf x) :=
  fun x _ _ h => ⟨pair_eq_of_shiftSafe x.t h, P_iff_Pf_of_shiftSafe x h⟩

/-- b ⊆ ¬shiftSafe. -/
theorem claim_member_not_shiftSafe : ∀ x, member x = true → shiftSafe x.t = false :=
  shiftSafe_of_member

end SystemF.Claims.tshift_tvar_all
