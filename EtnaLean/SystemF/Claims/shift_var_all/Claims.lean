import EtnaLean.SystemF.Claims.shift_var_all.BS
import EtnaLean.SystemF.Claims.shift_var_all.FS
import EtnaLean.SystemF.Claims.shift_var_all.FC
/-!
# SystemF/shift_var_all: the claims

* **BS** PROVED (`BS.lean`).
* **FC as written** REFUTED by fuel (`FC.lean`, `fcFuelWitness 999`); **FC modulo fuel**
  RESTRICTED, from `Lib.pstep_preserves_mod_fuel` for every input (b plays no role).
* **FS-step** REFUTED (`fsWitness`); **FS-checker** PROVED for every input, trivially (the mutation
  is in `shift`, which the checker never calls); **FS** REFUTED.
* **FS quantified**: the pure input condition `argsClosed` (every β-redex argument uses no
  variable bound by its own λs) is a sufficient footprint for the pair, `b ⊆ ¬argsClosed`, not
  exact; P and Pf read the step through the same (base) checker.
-/

namespace SystemF.Claims.shift_var_all
open SystemF Typ Term

/-- **BS** (PROVED). -/
theorem claim_BS : ∀ x, Valid x → member x = true → ¬ P x := bs_proved

/-- **FC as written** (REFUTED, by fuel). -/
theorem claim_FC_refuted : ∃ x, Valid x ∧ member x = true ∧ ¬ Pf x :=
  ⟨fcFuelWitness 999, fc_as_written_refuted⟩

/-- **FC modulo fuel** (RESTRICTED: eventually in the fuel; holds for every input). -/
theorem claim_FC_mod_fuel : ∀ x, Valid x → member x = true → ∀ (ty : Typ) (t' : Term),
    Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
    ∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true :=
  fun x hv hm ty t' => fc_mod_fuel x hv hm ty t'

/-- **FS-step** (REFUTED). -/
theorem claim_FS_step_refuted :
    ∃ x, Valid x ∧ member x = false ∧ Sb_shift_var_all.pstep x.t ≠ Sf.pstep x.t :=
  ⟨fsWitness, fs_step_refuted⟩

/-- **FS-checker** (PROVED, trivially: for every input). -/
theorem claim_FS_checker : ∀ x, Valid x → member x = false →
    Sb_shift_var_all.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  fun x _ _ => fs_checker x

/-- **FS** (REFUTED). -/
theorem claim_FS_refuted :
    ∃ x, Valid x ∧ member x = false ∧
      ¬ (Sb_shift_var_all.pstep x.t = Sf.pstep x.t ∧
        Sb_shift_var_all.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t) :=
  fs_refuted

/-- **FS quantified**: `argsClosed` is a sufficient footprint of the pair (for every input). -/
theorem claim_FS_footprint_sufficient : ∀ x : Input, argsClosed x.t = true →
    Sb_shift_var_all.pstep x.t = Sf.pstep x.t ∧
      Sb_shift_var_all.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  fs_of_argsClosed

/-- **FS quantified**: `b ⊆ ¬argsClosed`. -/
theorem claim_FS_member_not_argsClosed : ∀ x : Input, member x = true → argsClosed x.t = false :=
  member_argsClosed_false

/-- **FS quantified**: `argsClosed` is not exact (`¬argsClosed` does not force a difference). -/
theorem claim_FS_footprint_not_exact :
    ∃ x, Valid x ∧ argsClosed x.t = false ∧ Sb_shift_var_all.pstep x.t = Sf.pstep x.t :=
  ⟨notExactWitness, argsClosed_not_exact⟩

/-- **FS quantified**: `¬argsClosed ∖ b` holds a collateral change (step differs, P holds). -/
theorem claim_FS_collateral :
    ∃ x, Valid x ∧ member x = false ∧ argsClosed x.t = false ∧
      Sb_shift_var_all.pstep x.t ≠ Sf.pstep x.t ∧ P x :=
  ⟨fsWitness, fs_step_refuted.1, fs_step_refuted.2.1, fsWitness_not_argsClosed,
    fs_step_refuted.2.2, fsWitness_P⟩

/-- **FS quantified**: `¬argsClosed ∖ b` holds misses of b (step differs, P fails). -/
theorem claim_FS_miss :
    ∃ x, Valid x ∧ member x = false ∧ argsClosed x.t = false ∧ ¬ P x ∧
      Sb_shift_var_all.pstep x.t ≠ Sf.pstep x.t :=
  ⟨missWitness, missWitness_spec⟩

/-- **Factoring**: P and Pf read the step through the same checker, so they agree wherever the
steps agree, in particular on `argsClosed` inputs. -/
theorem claim_P_factoring (x : Input) :
    (P x ↔ stepOK x.t (Sb_shift_var_all.pstep x.t)) ∧ (Pf x ↔ stepOK x.t (Sf.pstep x.t)) :=
  ⟨P_iff_step x, Pf_iff_step x⟩

theorem claim_P_iff_Pf_of_argsClosed (x : Input) (h : argsClosed x.t = true) : P x ↔ Pf x :=
  P_iff_Pf_of_argsClosed x h

end SystemF.Claims.shift_var_all
