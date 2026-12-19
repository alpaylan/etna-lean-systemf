import EtnaLean.SystemF.Claims.subst_typ_tabs_no_incr.Pred
import EtnaLean.SystemF.Claims.subst_typ_tabs_no_incr.Bridge
import EtnaLean.SystemF.Claims.subst_typ_tabs_no_incr.BS
import EtnaLean.SystemF.Claims.subst_typ_tabs_no_incr.FC
import EtnaLean.SystemF.Claims.subst_typ_tabs_no_incr.FS
/-!
# SystemF/subst_typ_tabs_no_incr: the claims

* **BS** PROVED (`bug_soundness`, proof in `BS.lean`, over the buggy code's definitions and one
  `tshift`/`tsubst` commutation law of `Lib/Typ.lean`).
* **FC as written** REFUTED by fuel (`fc_refuted`, `FC.lean`).
* **FC modulo fuel** RESTRICTED (`fc_mod_fuel`): `Lib.pstep_preserves_mod_fuel`, for every input.
* **FC under a fuel hypothesis** RESTRICTED (`fc_under_fuel_stability`).
* **FS-checker** PROVED, trivially, for every input (`fs_checker`).
* **FS-step** REFUTED (`fs_step_refuted`); RESTRICTED under `tappBodiesNoTAbs` (`fs_restricted`).
* **FS** REFUTED (`fs_refuted`).
-/

namespace SystemF.Claims.subst_typ_tabs_no_incr
open SystemF Typ Term Env

/-! ## Bug soundness -/

/-- **BS: PROVED**. -/
theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := BS.bug_soundness

/-! ## Fix correctness -/

/-- **FC as written: REFUTED** (by fuel). -/
theorem fc_refuted : ∃ x, Valid x ∧ member x = true ∧ ¬ Pf x :=
  ⟨FC.fcWitness 999, FC.fc_refuted⟩

/-- **FC modulo fuel** (RESTRICTED); b plays no role. -/
theorem fc_mod_fuel : ∀ x, Valid x → member x = true → ∀ ty t',
    Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
    ∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true :=
  FC.fc_mod_fuel

/-- **FC under a fuel hypothesis** (RESTRICTED); b plays no role. -/
theorem fc_under_fuel_stability (x : Input) (hv : Valid x) (hm : member x = true)
    (hfuel : ∀ ty t', Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
      ∀ n, 1000 ≤ n → Lib.typeCheckN n .Empty t' ty = Lib.typeCheckN 1000 .Empty t' ty) :
    Pf x :=
  FC.fc_under_fuel_stability x hv hm hfuel

/-! ## Fix soundness -/

/-- **FS-checker: PROVED** for every input (trivial component: the mutation is in `substTyp`,
which the checker never calls). -/
theorem fs_checker : ∀ x, Valid x → member x = false →
    Sb_subst_typ_tabs_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  fun x _ _ => FS.fs_checker x

/-- `(ΛX<:⊤. ΛZ<:⊤. λy:Z. λw:⊤. w) [⊤]`: the annotation `Z` (`TVar 0` under one nested `TAbs`)
is in argument position and the variable used is `w : ⊤`, so it is not a member; the buggy step
replaces `Z` by `⊤`. -/
def fsWitness : Input :=
  ⟨TApp (TAbs Top (TAbs Top (Abs (TVar 0) (Abs Top (Var 0))))) Top⟩

theorem fsWitness_facts : Valid fsWitness ∧ member fsWitness = false ∧
    Sb_subst_typ_tabs_no_incr.pstep fsWitness.t ≠ Sf.pstep fsWitness.t := by
  unfold Valid; decide

/-- The witness is a collateral change: the steps differ but `P` holds (the reduct's type
`∀Z. ⊤→⊤→⊤` is below the input's `∀Z. Z→⊤→⊤`). -/
theorem fsWitness_P : P fsWitness := by unfold P Etna.Holds; decide

/-- **FS-step: REFUTED**. -/
theorem fs_step_refuted : ∃ x, Valid x ∧ member x = false ∧
    Sb_subst_typ_tabs_no_incr.pstep x.t ≠ Sf.pstep x.t :=
  ⟨fsWitness, fsWitness_facts⟩

/-- **FS: REFUTED** (through its step component). -/
theorem fs_refuted : ∃ x, Valid x ∧ member x = false ∧
    ¬ (Sb_subst_typ_tabs_no_incr.pstep x.t = Sf.pstep x.t ∧
      Sb_subst_typ_tabs_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t) :=
  ⟨fsWitness, fsWitness_facts.1, fsWitness_facts.2.1, fun h => fsWitness_facts.2.2 h.1⟩

/-! ## Quantifying the fix -/

/-- **FS RESTRICTED**: under the syntactic condition `tappBodiesNoTAbs` (no type-application
redex body has a `TAbs`), the pair (step, input type) of the buggy code is the base pair; this
holds for every input, valid or not. -/
theorem fs_restricted : ∀ x, Valid x → member x = false → FS.tappBodiesNoTAbs x.t = true →
    Sb_subst_typ_tabs_no_incr.pstep x.t = Sf.pstep x.t ∧
      Sb_subst_typ_tabs_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  fun x _ _ h => FS.fs_of_tappBodiesNoTAbs x h

/-- b ⊆ ¬`tappBodiesNoTAbs`. -/
theorem member_not_tappBodiesNoTAbs : ∀ x, member x = true → FS.tappBodiesNoTAbs x.t = false :=
  FS.tappBodiesNoTAbs_false_of_member

/-- Factoring: when the condition holds, `P` and `Pf` agree (the checkers are equal). -/
theorem P_iff_Pf_of_tappBodiesNoTAbs (x : Input) (h : FS.tappBodiesNoTAbs x.t = true) :
    P x ↔ Pf x :=
  FS.P_iff_Pf_of_pstep_eq x (FS.pstep_eq_of_tappBodiesNoTAbs x.t h)

/-- The condition is only sufficient: `(ΛX<:⊤. ΛZ<:⊤. λy:⊤. y) [⊤]` has a `TAbs` in a redex body,
but no annotation under it mentions a type variable, so both steps agree. -/
def inexactWitness : Input :=
  ⟨TApp (TAbs Top (TAbs Top (Abs Top (Var 0)))) Top⟩

theorem inexactWitness_facts : Valid inexactWitness ∧ member inexactWitness = false ∧
    FS.tappBodiesNoTAbs inexactWitness.t = false ∧
    Sb_subst_typ_tabs_no_incr.pstep inexactWitness.t = Sf.pstep inexactWitness.t := by
  unfold Valid; decide

/-- A non-member where the steps differ and `P` fails (the blind report's gap group "the spine's
tail contains another redex": `(ΛX<:⊤. ΛZ<:X. λy:Z. (λv:X. y) y) [⊤]`), so
¬`tappBodiesNoTAbs` ∖ b also contains predicate incompleteness. -/
def gapWitness : Input :=
  ⟨TApp (TAbs Top (TAbs (TVar 0) (Abs (TVar 0) (App (Abs (TVar 1) (Var 1)) (Var 0))))) Top⟩

theorem gapWitness_facts : Valid gapWitness ∧ member gapWitness = false ∧ ¬ P gapWitness ∧
    FS.tappBodiesNoTAbs gapWitness.t = false ∧
    Sb_subst_typ_tabs_no_incr.pstep gapWitness.t ≠ Sf.pstep gapWitness.t := by
  unfold Valid P Etna.Holds; decide

end SystemF.Claims.subst_typ_tabs_no_incr
