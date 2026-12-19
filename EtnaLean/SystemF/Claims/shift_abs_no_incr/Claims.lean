import EtnaLean.SystemF.Claims.shift_abs_no_incr.BS
import EtnaLean.SystemF.Claims.shift_abs_no_incr.FS
import EtnaLean.SystemF.Lib.FuelCounterexample
import EtnaLean.SystemF.Lib.Preserve
/-!
# SystemF/shift_abs_no_incr: the claims

* **BS** PROVED (`bug_soundness`, proof in `BS.lean`).
* **FC as written** REFUTED by fuel (`fc_refuted`): a member of b under a `λx:deepArr 999` binder.
* **FC modulo fuel** RESTRICTED (`fc_mod_fuel`): `Lib.pstep_preserves_mod_fuel`, for every input
  (b plays no role).
* **FS-checker** PROVED for every input (`fs_checker`; trivial, the checker never calls `shift`).
* **FS-step** REFUTED (`fs_step_refuted`), hence **FS** REFUTED (`fs_refuted`).
* **FS restricted** to the sufficient pure-input footprint `argsAbsClosed` (`fs_restricted`), with
  b ⊆ ¬footprint (`member_outside_footprint`); see `FS.lean`.
-/

namespace SystemF.Claims.shift_abs_no_incr
open SystemF Typ Term Env

/-! ## Bug soundness -/

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := BS.bug_soundness

/-! ## Fix correctness -/

/-- A member of b (`(λa:⊤. λb:⊤. a) (λf:⊤→⊤. f f)`) under a binder whose annotation `deepArr n`
the base reduct's `typeCheck` must compare with itself. -/
def fcWitness (n : Nat) : Input :=
  ⟨Abs (Lib.FuelCounterexample.deepArr n)
    (App (Abs Top (Abs Top (Var 1))) (Abs (Arr Top Top) (App (Var 0) (Var 0))))⟩

/-- **FC as written: REFUTED by fuel.** -/
theorem fc_refuted : Valid (fcWitness 999) ∧ member (fcWitness 999) = true ∧ ¬ Pf (fcWitness 999) := by
  unfold Valid Pf Etna.Holds
  set_option maxRecDepth 200000 in decide

/-- One size down, the same member passes Pf: the failure above is fuel only. -/
theorem fcWitness_998_Pf : Pf (fcWitness 998) := by
  unfold Pf Etna.Holds
  set_option maxRecDepth 200000 in decide

/-- **FC modulo fuel** (RESTRICTED): for every input, b playing no role. -/
theorem fc_mod_fuel : ∀ x, Valid x → member x = true → ∀ ty t',
    Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
    ∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true :=
  fun x _ _ ty t' h1 h2 => Lib.pstep_preserves_mod_fuel 40 x.t t' ty h1 h2

/-! ## Fix soundness -/

/-- **FS-checker: PROVED** for every input (trivially: the checker does not call `shift`). -/
theorem fs_checker : ∀ x, Valid x → member x = false →
    Sb_shift_abs_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  fun x _ _ => FS.fs_checker x

/-- **FS-step: REFUTED.** -/
theorem fs_step_refuted : ∃ w, Valid w ∧ member w = false ∧
    Sb_shift_abs_no_incr.pstep w.t ≠ Sf.pstep w.t :=
  ⟨FS.fsStepWitness, FS.fsStepWitness_refutes⟩

/-- **FS: REFUTED** (through its step conjunct). -/
theorem fs_refuted : ¬ ∀ x, Valid x → member x = false →
    (Sb_shift_abs_no_incr.pstep x.t = Sf.pstep x.t ∧
      Sb_shift_abs_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t) := by
  intro h
  obtain ⟨hv, hm, hne⟩ := FS.fsStepWitness_refutes
  exact hne (h _ hv hm).1

/-- **FS restricted** to the footprint `argsAbsClosed` (sufficient, pure input condition). -/
theorem fs_restricted : ∀ x, Valid x → member x = false → FS.argsAbsClosed x.t = true →
    Sb_shift_abs_no_incr.pstep x.t = Sf.pstep x.t ∧
      Sb_shift_abs_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  FS.fs_of_argsAbsClosed

/-- b ⊆ ¬footprint. -/
theorem member_outside_footprint : ∀ x, member x = true → FS.argsAbsClosed x.t = false :=
  FS.argsAbsClosed_false_of_member

/-- Factoring: P and Pf are the same function of the step (shared checker). -/
theorem P_factors : ∀ x, (P x ↔ Etna.Holds (FS.verdict x.t (Sb_shift_abs_no_incr.pstep x.t))) ∧
    (Pf x ↔ Etna.Holds (FS.verdict x.t (Sf.pstep x.t))) :=
  fun x => ⟨FS.P_iff x, FS.Pf_iff x⟩

end SystemF.Claims.shift_abs_no_incr
