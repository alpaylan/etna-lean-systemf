import EtnaLean.SystemF.Claims.subst_var_no_decr.Footprint
import EtnaLean.SystemF.Lib.Preserve
import EtnaLean.SystemF.Lib.FuelCounterexample
/-!
# SystemF/subst_var_no_decr: the claims

The mutant `subst_var_no_decr` changes `subst`'s `Var` case (`y > x` gives `Var y`, not
`Var (y - 1)`). `subst` is called only by `pstep`, so only the step changes; the type checker of
`Sb_subst_var_no_decr` is the base checker (`Bridge.lean`: `getTyp_eq`, `typeCheck_eq`).

* BS (`bug_soundness`, PROVED): a member's buggy reduct has a dangling variable (`Scope.lean`), so
  the reduct's check fails.
* FC as written (`fc_refuted`, REFUTED by fuel), FC modulo fuel (`fc_mod_fuel`, from
  `Lib.pstep_preserves_mod_fuel`, `member` unused), FC under a fuel hypothesis
  (`fc_of_fuel_saturated`).
* FS-step (`fs_step_refuted`, REFUTED), FS-checker (`fs_checker`, PROVED for every input: trivial),
  FS (`fs_refuted`, REFUTED); quantified by the sufficient input condition `redexBodiesClosed`
  (`Footprint.lean`; `fs_of_redexBodiesClosed`, `member_not_redexBodiesClosed`,
  `prop_eq_of_pstep_eq`, `redexBodiesClosed_not_exact`).
-/

namespace SystemF.Claims.subst_var_no_decr
open SystemF Typ Term Env Etna SystemF.Lib.FuelCounterexample

/-! ## Bug soundness -/

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro x hv hm hp
  obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hv
  have hclosed : hasFree 0 x.t = false := getTyp_closed 40 .Empty x.t ty hty
  have hdang : hasFree 0 (sbRed x.t) = true := escapesScope_sbRed 0 x.t hm
  apply hp
  show SpecSb_subst_var_no_decr.prop_SinglePreserve x.t = some false
  unfold SpecSb_subst_var_no_decr.prop_SinglePreserve
  rw [hty]
  cases hs : Sb_subst_var_no_decr.pstep x.t with
  | none =>
    have : sbRed x.t = x.t := by unfold sbRed; rw [hs]; rfl
    rw [this, hclosed] at hdang
    cases hdang
  | some t' =>
    have : sbRed x.t = t' := by unfold sbRed; rw [hs]; rfl
    rw [this] at hdang
    have hnone : Sb_subst_var_no_decr.getTyp 1000 .Empty t' = none := by
      cases h : Sb_subst_var_no_decr.getTyp 1000 .Empty t' with
      | none => rfl
      | some T =>
        have := getTyp_closed 1000 .Empty t' T h
        simp only [nvars] at this
        rw [this] at hdang
        cases hdang
    simp only [SpecLibSb_subst_var_no_decr.mtypeCheck, Sb_subst_var_no_decr.typeCheck, hnone]

/-! ## Fix correctness -/

/-- A member with a deep annotation: `λx:deepArr 999. (λy:Top. x) x`. The base reduct
`λx:deepArr 999. x` needs fuel 1001 to compare its type with itself. -/
def fcWitness : Term := Abs (deepArr 999) (App (Abs Top (Var 1)) (Var 0))

theorem prop_SinglePreserve_fcWitness : SpecSf.prop_SinglePreserve fcWitness = some false := by
  set_option maxRecDepth 200000 in decide

/-- FC as written is REFUTED by fuel. -/
theorem fc_refuted : Valid ⟨fcWitness⟩ ∧ member ⟨fcWitness⟩ = true ∧ ¬ Pf ⟨fcWitness⟩ := by
  refine ⟨?_, rfl, fun h => h prop_SinglePreserve_fcWitness⟩
  show (Sb_subst_var_no_decr.getTyp 40 .Empty fcWitness).isSome = true
  set_option maxRecDepth 200000 in decide

/-- FC modulo fuel (RESTRICTED): the library's preservation for every well-typed input; `member`
plays no role. -/
theorem fc_mod_fuel : ∀ x, Valid x → member x = true → ∀ ty t',
    Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
    ∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true :=
  fun x _ _ ty t' hty hs => Lib.pstep_preserves_mod_fuel 40 x.t t' ty hty hs

/-- FC under a fuel hypothesis (RESTRICTED): if fuel 1000 is saturated for the base reduct's check
(more fuel does not change the verdict), then `Pf` holds. -/
theorem fc_of_fuel_saturated (x : Input)
    (hfuel : ∀ ty t', Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
      ∀ n, 1000 ≤ n → Lib.typeCheckN n .Empty t' ty = Lib.typeCheckN 1000 .Empty t' ty) :
    Valid x → member x = true → Pf x := by
  intro hv hm hp
  change Spec.prop_SinglePreserve x.t = some false at hp
  unfold Spec.prop_SinglePreserve at hp
  cases hty : Impl.getTyp 40 .Empty x.t with
  | none => rw [hty] at hp; cases hp
  | some ty =>
    rw [hty] at hp
    cases hs : Impl.pstep x.t with
    | none => rw [hs] at hp; cases hp
    | some t' =>
      rw [hs] at hp
      obtain ⟨N, hN⟩ := fc_mod_fuel x hv hm ty t' hty hs
      have h1 := hN (max N 1000) (Nat.le_max_left _ _)
      rw [hfuel ty t' hty hs _ (Nat.le_max_right _ _)] at h1
      simp only [SpecLib.mtypeCheck, Lib.typeCheck_eq_typeCheckN, h1] at hp
      cases hp

/-! ## Fix soundness -/

/-- FS-checker, for every input (trivial: the mutation does not reach the checker). -/
theorem getTyp_agree (t : Term) :
    Sb_subst_var_no_decr.getTyp 40 .Empty t = Sf.getTyp 40 .Empty t := by
  rw [getTyp_eq]

theorem fs_checker : ∀ x, Valid x → member x = false →
    Sb_subst_var_no_decr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  fun x _ _ => getTyp_agree x.t

/-- The smallest FS-step witness (no valid non-member with at most 5 nodes has a changed step):
`λa:Top. λb:Top. (λc:Top. b) b`; the buggy reduct is `λa. λb. a` (the undecremented `Var 1`),
the base reduct `λa. λb. b`. -/
def fsWitness : Term := Abs Top (Abs Top (App (Abs Top (Var 1)) (Var 0)))

theorem fs_step_refuted : Valid ⟨fsWitness⟩ ∧ member ⟨fsWitness⟩ = false ∧
    Sb_subst_var_no_decr.pstep fsWitness ≠ Sf.pstep fsWitness := by
  refine ⟨rfl, rfl, by decide⟩

theorem fs_refuted : Valid ⟨fsWitness⟩ ∧ member ⟨fsWitness⟩ = false ∧
    ¬ (Sb_subst_var_no_decr.pstep fsWitness = Sf.pstep fsWitness ∧
      Sb_subst_var_no_decr.getTyp 40 .Empty fsWitness = Sf.getTyp 40 .Empty fsWitness) :=
  ⟨fs_step_refuted.1, fs_step_refuted.2.1, fun h => fs_step_refuted.2.2 h.1⟩

/-- The FS witness is a collateral change: its step changed, but `P` holds (both binders are
`Top`, so the reduct has the input's type). -/
theorem fsWitness_P : P ⟨fsWitness⟩ := by
  have h : SpecSb_subst_var_no_decr.prop_SinglePreserve fsWitness = some true := by decide
  intro hp; rw [h] at hp; cases hp

/-! ## FS quantified: the footprint `redexBodiesClosed` -/

/-- `redexBodiesClosed` is sufficient: the pair (step, checker verdict) is the base pair. -/
theorem fs_of_redexBodiesClosed : ∀ x : Input, redexBodiesClosed x.t = true →
    Sb_subst_var_no_decr.pstep x.t = Sf.pstep x.t ∧
      Sb_subst_var_no_decr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  fun x hr => ⟨(pstep_eq_of_redexBodiesClosed x.t hr).1, getTyp_agree x.t⟩

/-- `b ⊆ ¬ redexBodiesClosed` on valid inputs. -/
theorem member_not_redexBodiesClosed : ∀ x, Valid x → member x = true →
    redexBodiesClosed x.t = false := by
  intro x hv hm
  cases hr : redexBodiesClosed x.t with
  | false => rfl
  | true =>
    obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hv
    have hclosed := (pstep_eq_of_redexBodiesClosed x.t hr).2 0 (getTyp_closed 40 .Empty x.t ty hty)
    rw [escapesScope_sbRed 0 x.t hm] at hclosed
    cases hclosed

/-- Factoring: `P` reads the pair only (its reduct check is `typeCheck`, the same for both). -/
theorem prop_eq_of_pstep_eq (t : Term) (h : Sb_subst_var_no_decr.pstep t = Sf.pstep t) :
    SpecSb_subst_var_no_decr.prop_SinglePreserve t = SpecSf.prop_SinglePreserve t := by
  unfold SpecSb_subst_var_no_decr.prop_SinglePreserve
  change _ = Spec.prop_SinglePreserve t
  unfold Spec.prop_SinglePreserve
  rw [h, getTyp_agree]
  cases Impl.getTyp 40 .Empty t with
  | none => rfl
  | some ty =>
    cases Impl.pstep t with
    | none => rfl
    | some t' =>
      show some (Sb_subst_var_no_decr.typeCheck .Empty t' ty) = some (Impl.typeCheck .Empty t' ty)
      rw [typeCheck_eq]

theorem P_iff_Pf_of_redexBodiesClosed (x : Input) (hr : redexBodiesClosed x.t = true) :
    P x ↔ Pf x := by
  unfold P Pf
  rw [prop_eq_of_pstep_eq x.t (fs_of_redexBodiesClosed x hr).1]

/-- `redexBodiesClosed` is not exact: here an inner redex body points past its λ
(`(λe:Top. a) a`), but the outer redex discards that argument, so both steps agree. -/
def footprintGapWitness : Term :=
  Abs Top (App (Abs Top (Abs Top (Var 0))) (App (Abs Top (Var 1)) (Var 0)))

theorem redexBodiesClosed_not_exact : Valid ⟨footprintGapWitness⟩ ∧
    member ⟨footprintGapWitness⟩ = false ∧ redexBodiesClosed footprintGapWitness = false ∧
    Sb_subst_var_no_decr.pstep footprintGapWitness = Sf.pstep footprintGapWitness := by
  refine ⟨rfl, rfl, rfl, by decide⟩

/-- Predicate incompleteness in `¬ redexBodiesClosed ∖ b` (blind report's "wrong binder" class):
the undecremented variable names the next binder out, of another type, so `P` fails. -/
def wrongBinderWitness : Term := Abs Top (Abs (All Top Top) (App (Abs Top (Var 1)) (Var 0)))

theorem wrongBinderWitness_not_P : Valid ⟨wrongBinderWitness⟩ ∧
    member ⟨wrongBinderWitness⟩ = false ∧ redexBodiesClosed wrongBinderWitness = false ∧
    ¬ P ⟨wrongBinderWitness⟩ := by
  have h : SpecSb_subst_var_no_decr.prop_SinglePreserve wrongBinderWitness = some false := by
    decide
  exact ⟨rfl, rfl, rfl, fun hp => hp h⟩

end SystemF.Claims.subst_var_no_decr
