import EtnaLean.SystemF.Claims.get_bound_no_shift.Bridge
import EtnaLean.SystemF.Claims.get_bound_no_shift.Pred
import EtnaLean.SystemF.Lib.Preserve
/-!
# SystemF/get_bound_no_shift: fix soundness and its quantification

The mutation is in `getBound`, which only the checker calls (`promoteTVar`, `subCheck`, and so
`getTyp`, `typeCheck`; `wfTyp` reads only `isSome`). The step does not call it.

* **FS-step: PROVED, trivially** (`fs_step`): `Sb.pstep = Sf.pstep` on every term (`pstep_eq`,
  Bridge.lean). This holds for every input, so it is no evidence about b.
* **FS-checker: REFUTED** (`fs_checker_refuted`, 5 term nodes, no redex; an enumeration found
  none with ≤ 4 nodes, using annotations from {Top, TVar 0, TVar 1, Top→TVar 0, Top→TVar 1,
  ∀Top.TVar 1, ∀Top.TVar 2}): `ΛA<:Top. ΛB<:(∀Z<:Top. A). λb:B. b [Top]`. The buggy checker reads
  `B`'s bound `∀Z. A` unshifted, in `B`'s own scope, as `∀Z. B`, so `b [Top] : B`; the base code
  gives `A`.

Quantification: FS is the checker conjunct.
* a clean input condition `boundsClosed t`: every type-variable bound in the input is a closed type.
  That covers the `TAbs` annotations and every `∀` bound inside any annotation. Under it the buggy
  `getBound` returns what the base one returns (shifting a closed type does nothing). So the two
  checkers agree on the input (`fs_of_boundsClosed`). They also agree on the reduct, which keeps the
  condition (`boundsClosed_pstep`), so P and Pf compute the same (`prop_eq_of_boundsClosed`, the
  factoring through the variant's own checker). Members violate it
  (`boundsClosed_of_member`, b ⊆ ¬r). It is not exact (`boundsOpen_agree`, `masked_witness`).
-/

namespace SystemF.Claims.get_bound_no_shift
open SystemF Typ Term Env

/-! ## FS-step: trivial -/

/-- **FS-step: PROVED** for every input (the step does not call `getBound`). -/
theorem fs_step (x : Input) : Sb.pstep x.t = Sf.pstep x.t := by rw [pstep_eq]

/-! ## FS-checker: refuted -/

/-- `ΛA<:Top. ΛB<:(∀Z<:Top. A). λb:B. b [Top]`. -/
def fsCheckerWitness : Input := ⟨TAbs Top (TAbs (All Top (TVar 1)) (Abs (TVar 0) (TApp (Var 0) Top)))⟩

/-- **FS-checker: REFUTED.** -/
theorem fs_checker_refuted : Valid fsCheckerWitness ∧ member fsCheckerWitness = false ∧
    Sb.getTyp 40 .Empty fsCheckerWitness.t ≠ Sf.getTyp 40 .Empty fsCheckerWitness.t := by
  unfold Valid; decide

/-- **FS (the conjunction): REFUTED**, by the checker conjunct. -/
theorem fs_refuted : ∃ x, Valid x ∧ member x = false ∧
    ¬ (Sb.pstep x.t = Sf.pstep x.t ∧ Sb.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t) :=
  ⟨fsCheckerWitness, fs_checker_refuted.1, fs_checker_refuted.2.1, fun h => fs_checker_refuted.2.2 h.2⟩

/-! ## A clean sufficient condition: closed bounds -/

/-- Every `∀` bound inside the type is a closed type. -/
def bc : Typ → Bool
  | Top => true
  | TVar _ => true
  | Arr a b => bc a && bc b
  | All a b => Lib.tcl 0 a && bc a && bc b

/-- Every type-variable bound of the term is a closed type: the `TAbs` annotations, and the `∀`
bounds inside every annotation (`Abs` and `TAbs` annotations, `TApp` arguments). -/
def boundsClosed : Term → Bool
  | Var _ => true
  | Abs ty b => bc ty && boundsClosed b
  | App a b => boundsClosed a && boundsClosed b
  | TAbs ty b => Lib.tcl 0 ty && bc ty && boundsClosed b
  | TApp a ty => boundsClosed a && bc ty

/-- Every bound of the environment is closed, and so is every `∀` bound in its types. -/
def envBoundsClosed : Env → Bool
  | .Empty => true
  | EVar e ty => bc ty && envBoundsClosed e
  | EBound e ty => Lib.tcl 0 ty && bc ty && envBoundsClosed e

theorem envBoundsClosed_empty : envBoundsClosed .Empty = true := rfl

theorem tshift_of_tcl {n k : Nat} {T : Typ} (h : Lib.tcl n T = true) (hk : n ≤ k) :
    Sf.tshift k T = T := by
  induction T generalizing n k with
  | Top => rfl
  | TVar y =>
    simp only [Lib.tcl, decide_eq_true_eq] at h
    rw [Lib.tshift_tvar]; simp only [ite_eq_right_iff]; omega
  | Arr a b iha ihb =>
    simp only [Lib.tcl, Bool.and_eq_true] at h
    simp [iha h.1 hk, ihb h.2 hk]
  | All a b iha ihb =>
    simp only [Lib.tcl, Bool.and_eq_true] at h
    simp [Lib.tshift_all, iha h.1 hk, ihb h.2 (Nat.add_le_add_right hk 1)]

theorem tsubst_of_tcl {n x : Nat} {T : Typ} (S : Typ) (h : Lib.tcl n T = true) (hx : n ≤ x) :
    Sf.tsubst T x S = T := by
  induction T generalizing n x S with
  | Top => rfl
  | TVar y =>
    simp only [Lib.tcl, decide_eq_true_eq] at h
    rw [Lib.tsubst_tvar]; simp only [ite_eq_left_iff]; omega
  | Arr a b iha ihb =>
    simp only [Lib.tcl, Bool.and_eq_true] at h
    simp [iha S h.1 hx, ihb S h.2 hx]
  | All a b iha ihb =>
    simp only [Lib.tcl, Bool.and_eq_true] at h
    simp [Lib.tsubst_all, iha S h.1 hx, ihb _ h.2 (Nat.add_le_add_right hx 1)]

theorem bc_tshift (k : Nat) {T : Typ} (h : bc T = true) : bc (Sf.tshift k T) = true := by
  induction T generalizing k with
  | Top => rfl
  | TVar y => rw [Lib.tshift_tvar]; split <;> rfl
  | Arr a b iha ihb =>
    simp only [bc, Bool.and_eq_true] at h
    simp [bc, iha _ h.1, ihb _ h.2]
  | All a b iha ihb =>
    simp only [bc, Bool.and_eq_true] at h
    simp [Lib.tshift_all, bc, tshift_of_tcl h.1.1 (Nat.zero_le _), h.1.1, h.1.2, ihb _ h.2]

theorem bc_tsubst {T S : Typ} (x : Nat) (hT : bc T = true) (hS : bc S = true) :
    bc (Sf.tsubst T x S) = true := by
  induction T generalizing x S with
  | Top => rfl
  | TVar y =>
    rw [Lib.tsubst_tvar]
    split
    · rfl
    · split
      · exact hS
      · rfl
  | Arr a b iha ihb =>
    simp only [bc, Bool.and_eq_true] at hT
    simp [bc, iha _ hT.1 hS, ihb _ hT.2 hS]
  | All a b iha ihb =>
    simp only [bc, Bool.and_eq_true] at hT
    simp [Lib.tsubst_all, bc, tsubst_of_tcl S hT.1.1 (Nat.zero_le _), hT.1.1, hT.1.2,
      ihb _ hT.2 (bc_tshift 0 hS)]

/-! ### The two checkers agree on closed bounds -/

/-- With closed bounds, the unshifted bound is the shifted one. -/
theorem getBound_agree {e : Env} (he : envBoundsClosed e = true) (x : Nat) :
    Sb.getBound e x = Sf.getBound e x ∧
      ∀ B, Sf.getBound e x = some B → Lib.tcl 0 B = true ∧ bc B = true := by
  induction e generalizing x with
  | Empty => simp [Sb_get_bound_no_shift.getBound]
  | EVar e ty ih =>
    simp only [envBoundsClosed, Bool.and_eq_true] at he
    simpa [Sb_get_bound_no_shift.getBound] using ih he.2 x
  | EBound e ty ih =>
    simp only [envBoundsClosed, Bool.and_eq_true] at he
    cases x with
    | zero =>
      simp [Sb_get_bound_no_shift.getBound, tshift_of_tcl he.1.1 (Nat.zero_le _), he.1.1, he.1.2]
    | succ x =>
      obtain ⟨h1, h2⟩ := ih he.2 x
      simp only [Sb_get_bound_no_shift.getBound, Lib.getBound_ebound_succ, Nat.add_one_ne_zero,
        ite_false, Nat.add_sub_cancel, h1]
      cases hb : Sf.getBound e x with
      | none => simp
      | some B =>
        obtain ⟨hc, hbc⟩ := h2 B hb
        simp [tshift_of_tcl hc (Nat.zero_le _), hc, hbc]

theorem getVar_bc {e : Env} (he : envBoundsClosed e = true) {x : Nat} {U : Typ}
    (h : Sf.getVar e x = some U) : bc U = true := by
  induction e generalizing x U with
  | Empty => simp at h
  | EVar e ty ih =>
    simp only [envBoundsClosed, Bool.and_eq_true] at he
    cases x with
    | zero => simp at h; subst h; exact he.1
    | succ x => exact ih he.2 (by simpa using h)
  | EBound e ty ih =>
    simp only [envBoundsClosed, Bool.and_eq_true] at he
    simp only [Lib.getVar_ebound, Option.map_eq_some_iff] at h
    obtain ⟨U', hU', rfl⟩ := h
    exact bc_tshift 0 (ih he.2 hU')

theorem promoteTVar_agree (n : Nat) {e : Env} (he : envBoundsClosed e = true) {T : Typ}
    (hT : bc T = true) :
    Sb.promoteTVar n e T = Sf.promoteTVar n e T ∧
      ∀ R, Sf.promoteTVar n e T = some R → bc R = true := by
  induction n generalizing T with
  | zero => simp [Sb_get_bound_no_shift.promoteTVar, Impl.promoteTVar]
  | succ n ih =>
    cases T with
    | TVar y =>
      obtain ⟨h1, h2⟩ := getBound_agree he y
      simp only [Sb_get_bound_no_shift.promoteTVar, Impl.promoteTVar, h1]
      cases hb : Sf.getBound e y with
      | none => simp
      | some B => exact ih (h2 B hb).2
    | _ =>
      simp only [Sb_get_bound_no_shift.promoteTVar, Impl.promoteTVar, wfEnv_eq, wfTyp_eq]
      refine ⟨by first | rfl | trivial, fun R hR => ?_⟩
      split at hR <;> simp_all

theorem subCheck_agree (n : Nat) {e : Env} (he : envBoundsClosed e = true) {S T : Typ}
    (hS : bc S = true) (hT : bc T = true) : Sb.subCheck n e S T = Sf.subCheck n e S T := by
  induction n generalizing e S T with
  | zero => rfl
  | succ n ih =>
    cases S with
    | TVar x =>
      cases T with
      | Top => simp [Sb_get_bound_no_shift.subCheck, Impl.subCheck, wfEnv_eq, wfTyp_eq]
      | _ =>
        obtain ⟨h1, h2⟩ := getBound_agree he x
        simp only [Sb_get_bound_no_shift.subCheck, Impl.subCheck, wfEnv_eq, wfTyp_eq, h1]
        cases hb : Sf.getBound e x with
        | none => rfl
        | some B => simp [ih he (h2 B hb).2 hT]
    | Top => cases T <;> simp [Sb_get_bound_no_shift.subCheck, Impl.subCheck, wfEnv_eq, wfTyp_eq]
    | Arr a b =>
      cases T with
      | Arr c d =>
        simp only [bc, Bool.and_eq_true] at hS hT
        simp only [Sb_get_bound_no_shift.subCheck, Impl.subCheck, ih he hT.1 hS.1, ih he hS.2 hT.2]
      | _ => simp [Sb_get_bound_no_shift.subCheck, Impl.subCheck, wfEnv_eq, wfTyp_eq]
    | All a b =>
      cases T with
      | All c d =>
        simp only [bc, Bool.and_eq_true] at hS hT
        simp only [Sb_get_bound_no_shift.subCheck, Impl.subCheck, ih he hT.1.2 hS.1.2,
          ih (e := EBound e c) (by simp [envBoundsClosed, hT.1.1, hT.1.2, he]) hS.2 hT.2]
      | _ => simp [Sb_get_bound_no_shift.subCheck, Impl.subCheck, wfEnv_eq, wfTyp_eq]

/-- The base checker keeps `∀` bounds closed. -/
theorem getTyp_bc {n : Nat} {t : Term} {e : Env} {T : Typ} (he : envBoundsClosed e = true)
    (h : boundsClosed t = true) (hT : Sf.getTyp n e t = some T) : bc T = true := by
  induction t generalizing e T with
  | Var x =>
    simp only [Impl.getTyp] at hT
    split at hT
    · exact getVar_bc he hT
    · simp at hT
  | Abs ty b ih =>
    simp only [boundsClosed, Bool.and_eq_true] at h
    simp only [Impl.getTyp] at hT
    split at hT
    · rename_i T2 hb
      cases hT
      simp [bc, h.1, ih (by simp [envBoundsClosed, h.1, he]) h.2 hb]
    · simp at hT
  | TAbs ty b ih =>
    simp only [boundsClosed, Bool.and_eq_true] at h
    simp only [Impl.getTyp] at hT
    split at hT
    · rename_i T2 hb
      cases hT
      simp [bc, h.1.1, h.1.2, ih (by simp [envBoundsClosed, h.1.1, h.1.2, he]) h.2 hb]
    · simp at hT
  | App t1 t2 ih1 ih2 =>
    simp only [boundsClosed, Bool.and_eq_true] at h
    simp only [Impl.getTyp] at hT
    split at hT
    · simp at hT
    · rename_i T1 h1
      split at hT
      · rename_i A B hp
        have hc := (promoteTVar_agree n he (ih1 he h.1 h1)).2 _ hp
        simp only [bc, Bool.and_eq_true] at hc
        split at hT
        · split at hT
          · cases hT; exact hc.2
          · simp at hT
        · simp at hT
      · simp at hT
  | TApp t1 S ih =>
    simp only [boundsClosed, Bool.and_eq_true] at h
    simp only [Impl.getTyp] at hT
    split at hT
    · rename_i T1 h1
      split at hT
      · rename_i A B hp
        have hc := (promoteTVar_agree n he (ih he h.1 h1)).2 _ hp
        simp only [bc, Bool.and_eq_true] at hc
        split at hT
        · cases hT; exact bc_tsubst 0 hc.2 h.2
        · simp at hT
      · simp at hT
    · simp at hT

/-- On closed bounds in an environment with closed bounds the buggy checker is the base checker. -/
theorem getTyp_agree (n : Nat) {t : Term} {e : Env} (he : envBoundsClosed e = true)
    (h : boundsClosed t = true) : Sb.getTyp n e t = Sf.getTyp n e t := by
  induction t generalizing e with
  | Var x => simp [Sb_get_bound_no_shift.getTyp, Impl.getTyp, wfEnv_eq, getVar_eq]
  | Abs ty b ih =>
    simp only [boundsClosed, Bool.and_eq_true] at h
    simp only [Sb_get_bound_no_shift.getTyp, Impl.getTyp]
    rw [ih (by simp [envBoundsClosed, h.1, he]) h.2]
    cases Sf.getTyp n (EVar e ty) b <;> rfl
  | TAbs ty b ih =>
    simp only [boundsClosed, Bool.and_eq_true] at h
    simp only [Sb_get_bound_no_shift.getTyp, Impl.getTyp]
    rw [ih (by simp [envBoundsClosed, h.1.1, h.1.2, he]) h.2]
    cases Sf.getTyp n (EBound e ty) b <;> rfl
  | App t1 t2 ih1 ih2 =>
    simp only [boundsClosed, Bool.and_eq_true] at h
    simp only [Sb_get_bound_no_shift.getTyp, Impl.getTyp]
    rw [ih1 he h.1, ih2 he h.2]
    cases h1 : Sf.getTyp n e t1 with
    | none => rfl
    | some T1 =>
      have hp := promoteTVar_agree n he (getTyp_bc he h.1 h1)
      dsimp only
      rw [hp.1]
      cases hpr : Sf.promoteTVar n e T1 with
      | none => rfl
      | some R =>
        have hR := hp.2 R hpr
        cases R with
        | Arr A B =>
          simp only [bc, Bool.and_eq_true] at hR
          cases h2 : Sf.getTyp n e t2 with
          | none => rfl
          | some T2 => simp only [subCheck_agree n he (getTyp_bc he h.2 h2) hR.1]
        | _ => rfl
  | TApp t1 S ih =>
    simp only [boundsClosed, Bool.and_eq_true] at h
    simp only [Sb_get_bound_no_shift.getTyp, Impl.getTyp]
    rw [ih he h.1]
    cases h1 : Sf.getTyp n e t1 with
    | none => rfl
    | some T1 =>
      have hp := promoteTVar_agree n he (getTyp_bc he h.1 h1)
      dsimp only
      rw [hp.1]
      cases hpr : Sf.promoteTVar n e T1 with
      | none => rfl
      | some R =>
        have hR := hp.2 R hpr
        cases R with
        | All A B =>
          simp only [bc, Bool.and_eq_true] at hR
          simp only [subCheck_agree n he h.2 hR.1.2, tsubst_eq]
        | _ => rfl

/-! ### The base step keeps the bounds closed -/

theorem boundsClosed_shift (c : Int) (t : Term) :
    boundsClosed (Sf.shift c t) = boundsClosed t := by
  induction t generalizing c with
  | Var y => simp only [Impl.shift]; split <;> rfl
  | _ => simp_all [Impl.shift, boundsClosed]

theorem boundsClosed_shiftTyp {t : Term} (k : Nat) (h : boundsClosed t = true) :
    boundsClosed (Sf.shiftTyp k t) = true := by
  induction t generalizing k with
  | Var _ => rfl
  | App a b iha ihb =>
    simp only [boundsClosed, Bool.and_eq_true] at h
    simp [Impl.shiftTyp, boundsClosed, iha _ h.1, ihb _ h.2]
  | Abs ty b ih =>
    simp only [boundsClosed, Bool.and_eq_true] at h
    simp [Impl.shiftTyp, boundsClosed, ih _ h.2, bc_tshift _ h.1]
  | TAbs ty b ih =>
    simp only [boundsClosed, Bool.and_eq_true] at h
    simp [Impl.shiftTyp, boundsClosed, ih _ h.2, tshift_of_tcl h.1.1 (Nat.zero_le _), h.1.1, h.1.2]
  | TApp a ty ih =>
    simp only [boundsClosed, Bool.and_eq_true] at h
    simp [Impl.shiftTyp, boundsClosed, ih _ h.1, bc_tshift _ h.2]

theorem boundsClosed_subst {t t' : Term} (x : Nat) (h : boundsClosed t = true)
    (h' : boundsClosed t' = true) : boundsClosed (Sf.subst t x t') = true := by
  induction t generalizing x t' with
  | Var y => simp only [Impl.subst]; split <;> (try split) <;> simp_all [boundsClosed]
  | Abs ty b ih =>
    simp only [boundsClosed, Bool.and_eq_true] at h
    have := ih (t' := Sf.shift 0 t') (1 + x) h.2 (by rw [boundsClosed_shift]; exact h')
    simp [Impl.subst, boundsClosed, h.1, this]
  | TAbs ty b ih =>
    simp only [boundsClosed, Bool.and_eq_true] at h
    have := ih (t' := Sf.shiftTyp 0 t') x h.2 (boundsClosed_shiftTyp 0 h')
    simp [Impl.subst, boundsClosed, h.1.1, h.1.2, this]
  | _ => simp_all [Impl.subst, boundsClosed]

theorem boundsClosed_substTyp {t : Term} {S : Typ} (x : Nat) (h : boundsClosed t = true)
    (hS : bc S = true) : boundsClosed (Sf.substTyp t x S) = true := by
  induction t generalizing x S with
  | Var _ => rfl
  | App a b iha ihb =>
    simp only [boundsClosed, Bool.and_eq_true] at h
    simp [Impl.substTyp, boundsClosed, iha _ h.1 hS, ihb _ h.2 hS]
  | Abs ty b ih =>
    simp only [boundsClosed, Bool.and_eq_true] at h
    simp [Impl.substTyp, boundsClosed, ih _ h.2 hS, bc_tsubst _ h.1 hS]
  | TAbs ty b ih =>
    simp only [boundsClosed, Bool.and_eq_true] at h
    simp [Impl.substTyp, boundsClosed, ih _ h.2 (bc_tshift 0 hS),
      tsubst_of_tcl S h.1.1 (Nat.zero_le _), h.1.1, h.1.2]
  | TApp a ty ih =>
    simp only [boundsClosed, Bool.and_eq_true] at h
    simp [Impl.substTyp, boundsClosed, ih _ h.1 hS, bc_tsubst _ h.2 hS]

theorem fromMaybe_boundsClosed {t : Term} (h : boundsClosed t = true)
    (hs : ∀ t', Sf.pstep t = some t' → boundsClosed t' = true) :
    boundsClosed (Sf.fromMaybe t (Sf.pstep t)) = true := by
  cases hp : Sf.pstep t with
  | none => exact h
  | some t' => exact hs t' hp

/-- The base step keeps the bounds closed. -/
theorem boundsClosed_pstep {t : Term} (h : boundsClosed t = true) :
    ∀ t', Sf.pstep t = some t' → boundsClosed t' = true := by
  induction t with
  | Var _ => intro t' hs; simp [Impl.pstep] at hs
  | Abs ty b ih =>
    intro t' hs
    simp only [boundsClosed, Bool.and_eq_true] at h
    obtain ⟨b', hb, rfl⟩ := Lib.pstep_abs_some hs
    simp [boundsClosed, h.1, ih h.2 b' hb]
  | TAbs ty b ih =>
    intro t' hs
    simp only [boundsClosed, Bool.and_eq_true] at h
    obtain ⟨b', hb, rfl⟩ := Lib.pstep_tabs_some hs
    simp [boundsClosed, h.1.1, h.1.2, ih h.2 b' hb]
  | App t1 t2 ih1 ih2 =>
    intro t' hs
    simp only [boundsClosed, Bool.and_eq_true] at h
    by_cases habs : ∃ a b, t1 = Abs a b
    · obtain ⟨a, b, rfl⟩ := habs
      rw [Impl.pstep.eq_2] at hs
      cases hs
      simp only [boundsClosed, Bool.and_eq_true] at h
      refine boundsClosed_subst 0 (fromMaybe_boundsClosed h.1.2 fun b' hb => ?_)
        (fromMaybe_boundsClosed h.2 (ih2 h.2))
      have := ih1 (by simp [boundsClosed, h.1.1, h.1.2]) (Abs a b') (by simp [Impl.pstep, hb])
      simp only [boundsClosed, Bool.and_eq_true] at this
      exact this.2
    · rw [Lib.pstep_app_some (fun a b hab => habs ⟨a, b, hab⟩) hs]
      simp [boundsClosed, fromMaybe_boundsClosed h.1 (ih1 h.1),
        fromMaybe_boundsClosed h.2 (ih2 h.2)]
  | TApp t ty ih =>
    intro t' hs
    simp only [boundsClosed, Bool.and_eq_true] at h
    by_cases habs : ∃ a b, t = TAbs a b
    · obtain ⟨a, b, rfl⟩ := habs
      rw [Impl.pstep.eq_5] at hs
      cases hs
      simp only [boundsClosed, Bool.and_eq_true] at h
      have hb : boundsClosed (Sf.fromMaybe b (Sf.pstep b)) = true := by
        refine fromMaybe_boundsClosed h.1.2 fun b' hb => ?_
        have := ih (by simp [boundsClosed, h.1.1, h.1.2]) (TAbs a b') (by simp [Impl.pstep, hb])
        simp only [boundsClosed, Bool.and_eq_true] at this
        exact this.2
      exact boundsClosed_substTyp 0 hb h.2
    · obtain ⟨b', hb, rfl⟩ := Lib.pstep_tapp_some (fun a b hab => habs ⟨a, b, hab⟩) hs
      simp [boundsClosed, h.2, ih h.1 b' hb]

/-! ### FS and the factoring under closed bounds -/

/-- **FS under closed bounds** (RESTRICTED): the pair agrees. -/
theorem fs_of_boundsClosed (x : Input) (h : boundsClosed x.t = true) :
    Sb.pstep x.t = Sf.pstep x.t ∧ Sb.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  ⟨fs_step x, getTyp_agree 40 envBoundsClosed_empty h⟩

/-- **Factoring**: under closed bounds the reduct keeps them, so the two checkers also agree on the
reduct's check (`typeCheck`), and the property computes the same on both codes. -/
theorem prop_eq_of_boundsClosed (x : Input) (h : boundsClosed x.t = true) :
    SpecSb_get_bound_no_shift.prop_SinglePreserve x.t = Spec.prop_SinglePreserve x.t := by
  simp only [SpecSb_get_bound_no_shift.prop_SinglePreserve, Spec.prop_SinglePreserve,
    getTyp_agree 40 envBoundsClosed_empty h, pstep_eq]
  cases hty : Sf.getTyp 40 .Empty x.t with
  | none => rfl
  | some ty =>
    have hbty := getTyp_bc envBoundsClosed_empty h hty
    cases hs : Sf.pstep x.t with
    | none => rfl
    | some t' =>
      have hc := boundsClosed_pstep h t' hs
      simp only [SpecLibSb_get_bound_no_shift.mtypeCheck, SpecLib.mtypeCheck,
        Sb_get_bound_no_shift.typeCheck, Impl.typeCheck,
        getTyp_agree 1000 envBoundsClosed_empty hc]
      cases hr : Sf.getTyp 1000 .Empty t' with
      | none => rfl
      | some ty' =>
        simp only [subCheck_agree 1000 envBoundsClosed_empty
          (getTyp_bc envBoundsClosed_empty hc hr) hbty]

theorem P_iff_Pf_of_boundsClosed (x : Input) (h : boundsClosed x.t = true) : P x ↔ Pf x := by
  simp only [P, Pf, SpecSf.prop_SinglePreserve, prop_eq_of_boundsClosed x h]

/-! ### b ⊆ ¬r -/

theorem tcl_false_of_occursAt {pos : Bool} {n : Nat} {E : Typ} (h : occursAt pos n E = true) :
    Lib.tcl n E = false := by
  induction E generalizing pos n with
  | Top => simp [occursAt] at h
  | TVar m =>
    simp only [occursAt, Bool.and_eq_true, beq_iff_eq] at h
    simp [Lib.tcl, h.2]
  | Arr a b iha ihb =>
    simp only [occursAt, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [Lib.tcl, iha h]
    · simp [Lib.tcl, ihb h]
  | All a b iha ihb =>
    simp only [occursAt, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [Lib.tcl, iha h]
    · simp [Lib.tcl, ihb h]

theorem not_tcl_of_occursAt {pos : Bool} {n m : Nat} {E : Typ} (h : occursAt pos n E = true)
    (hm : m ≤ n) (hc : Lib.tcl m E = true) : False := by
  have := Lib.tcl_mono hc hm
  rw [tcl_false_of_occursAt h] at this
  simp at this

theorem occurs_of_resultMentions {direct : Bool} {n : Nat} {bnd a e : Typ}
    (h : resultMentions direct n bnd a e = true) : ∃ pos n', n ≤ n' ∧ occursAt pos n' e = true := by
  simp only [resultMentions, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact ⟨_, _, Nat.le_refl _, h.1⟩
  · exact ⟨_, _, Nat.le_refl _, h.1.1⟩
  · exact ⟨_, _, Nat.le_succ _, h.1.1⟩
  · exact ⟨_, _, Nat.le_succ _, h.1⟩

/-- A bounded use's bound mentions a type variable bound outside it. -/
theorem bound_open_of_boundedUseMentions {j : Nat} {a : Typ} {bnd : Typ} {t : Term}
    (h : boundedUseMentions j a (TAbs bnd t) = true) : Lib.tcl 0 bnd = false := by
  unfold boundedUseMentions at h
  split at h
  · rename_i d e v heq
    simp only [Term.TAbs.injEq] at heq
    obtain ⟨rfl, -⟩ := heq
    cases hc : Lib.tcl 0 (Arr d e) with
    | false => rfl
    | true =>
      exfalso
      simp only [Lib.tcl, Bool.and_eq_true] at hc
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with h | ⟨⟨rfl, -⟩, -⟩
      · obtain ⟨pos, n', hn', ho⟩ := occurs_of_resultMentions h
        exact not_tcl_of_occursAt ho (Nat.zero_le _) hc.2
      · simp [Lib.tcl] at hc
  · rename_i d e c heq
    simp only [Term.TAbs.injEq] at heq
    obtain ⟨rfl, -⟩ := heq
    cases hc : Lib.tcl 0 (All d e) with
    | false => rfl
    | true =>
      exfalso
      simp only [Lib.tcl, Bool.and_eq_true] at hc
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with h | ⟨⟨rfl, -⟩, -⟩
      · obtain ⟨pos, n', hn', ho⟩ := occurs_of_resultMentions h
        exact not_tcl_of_occursAt ho (by omega) hc.2
      · simp [Lib.tcl] at hc
  · simp at h

theorem not_boundsClosed_of_reachesBoundedUse (b : Term) :
    ∀ (j : Nat) (a : Typ), reachesBoundedUse j a b = true → boundsClosed b = true → False := by
  induction b with
  | Abs ty t ih =>
    intro j a h hc
    simp only [reachesBoundedUse] at h
    simp only [boundsClosed, Bool.and_eq_true] at hc
    exact ih j a h hc.2
  | TAbs bnd t ih =>
    intro j a h hc
    simp only [reachesBoundedUse, Bool.or_eq_true] at h
    simp only [boundsClosed, Bool.and_eq_true] at hc
    rcases h with h | h
    · rw [bound_open_of_boundedUseMentions h] at hc; simp at hc
    · exact ih (j + 1) a h hc.2
  | _ => intro j a h; simp [reachesBoundedUse] at h

theorem not_boundsClosed_of_redexReachesUse (t : Term) :
    redexReachesUse t = true → boundsClosed t = true → False := by
  induction t with
  | Abs ty t ih =>
    intro h hc
    simp only [redexReachesUse] at h
    simp only [boundsClosed, Bool.and_eq_true] at hc
    exact ih h hc.2
  | TAbs ty t ih =>
    intro h hc
    simp only [redexReachesUse] at h
    simp only [boundsClosed, Bool.and_eq_true] at hc
    exact ih h hc.2
  | TApp t1 A _ =>
    cases t1 with
    | TAbs B b =>
      intro h hc
      simp only [redexReachesUse] at h
      simp only [boundsClosed, Bool.and_eq_true] at hc
      exact not_boundsClosed_of_reachesBoundedUse b 0 A h hc.1.2
    | _ => intro h; simp [redexReachesUse] at h
  | _ => intro h; simp [redexReachesUse] at h

/-- **b ⊆ ¬r**: every member has a bound that mentions a type variable bound outside it. -/
theorem boundsClosed_of_member (x : Input) (hm : member x = true) : boundsClosed x.t = false := by
  cases h : boundsClosed x.t with
  | false => rfl
  | true => exact (not_boundsClosed_of_redexReachesUse x.t hm h).elim

/-! ## How the condition and b relate to the true difference -/

/-- `boundsClosed` is not exact: `ΛA<:Top. ΛB<:A. λx:B. x` has an open bound, but nothing looks it up. -/
theorem boundsOpen_agree :
    let w : Input := ⟨TAbs Top (TAbs (TVar 0) (Abs (TVar 0) (Var 0)))⟩
    Valid w ∧ member w = false ∧ boundsClosed w.t = false ∧
      Sb.pstep w.t = Sf.pstep w.t ∧ Sb.getTyp 40 .Empty w.t = Sf.getTyp 40 .Empty w.t := by
  unfold Valid; decide

/-- Masking, and a reduct-side checker difference: in `ΛA. ΛB<:(∀Z<:Top. A). λb:B. (λg:Top. g) (b [Top])`
the buggy lookup fires (`b [Top]` gets `B` instead of `A`), but the result is compared only with
`Top`, so the pair agrees. The common reduct is `fsCheckerWitness`'s term, which the two checkers
type differently (both verdicts are `true` here). -/
theorem masked_witness :
    let w : Input :=
      ⟨TAbs Top (TAbs (All Top (TVar 1)) (Abs (TVar 0) (App (Abs Top (Var 0)) (TApp (Var 0) Top))))⟩
    Valid w ∧ member w = false ∧ boundsClosed w.t = false ∧
      Sb.pstep w.t = Sf.pstep w.t ∧ Sb.getTyp 40 .Empty w.t = Sf.getTyp 40 .Empty w.t ∧
      Sf.pstep w.t = some fsCheckerWitness.t ∧
      Sb.getTyp 1000 .Empty fsCheckerWitness.t ≠ Sf.getTyp 1000 .Empty fsCheckerWitness.t ∧
      SpecSb_get_bound_no_shift.prop_SinglePreserve w.t = some true ∧
      Spec.prop_SinglePreserve w.t = some true := by
  unfold Valid; decide

/-- In ¬b, predicate incompleteness: a valid non-member on which P fails (the blind report's gap (b):
`X` in the argument slot of an arrow bound, `A` of the same kind). The buggy checker accepts the
input (reading `Y <: X→Top` as `Y <: Y→Top`); the base checker rejects it. -/
theorem miss_witness :
    let w : Input := ⟨TApp (TAbs Top (TAbs (Arr (TVar 0) Top) (Abs (TVar 0) (App (Var 0) (Var 0)))))
      (Arr Top Top)⟩
    Valid w ∧ member w = false ∧ ¬ P w ∧ boundsClosed w.t = false ∧
      Sb.getTyp 40 .Empty w.t ≠ Sf.getTyp 40 .Empty w.t := by
  unfold Valid P Etna.Holds; decide

/-- A reduct-side checker difference that changes P: the blind report's gap (a) (a chain of bounds
`X <: Top`, `V <: X`, `Y <: ∀Z<:V. Z`). It is a valid non-member, the pair agrees (same step, same
input type on both checkers), yet P fails on the buggy code and holds on the base code: the
two checkers disagree on the common reduct. So FS (the pair) does not bound where P can change. -/
theorem reduct_side_witness :
    let w : Input := ⟨TApp (TAbs Top (TAbs (TVar 0) (TAbs (All (TVar 0) (TVar 0))
      (Abs (TVar 0) (TApp (Var 0) (TVar 1)))))) Top⟩
    Valid w ∧ member w = false ∧ boundsClosed w.t = false ∧
      Sb.pstep w.t = Sf.pstep w.t ∧ Sb.getTyp 40 .Empty w.t = Sf.getTyp 40 .Empty w.t ∧
      ¬ P w ∧ Pf w := by
  unfold Valid P Pf Etna.Holds; decide

/-- In ¬b, collateral change: `fsCheckerWitness` changes the checker's verdict on the input, but it
does not step, so P holds on the buggy code. -/
theorem collateral_witness :
    Valid fsCheckerWitness ∧ member fsCheckerWitness = false ∧ P fsCheckerWitness ∧
      Sb.pstep fsCheckerWitness.t = none ∧
      Sb.getTyp 40 .Empty fsCheckerWitness.t ≠ Sf.getTyp 40 .Empty fsCheckerWitness.t := by
  unfold Valid P Etna.Holds; decide

end SystemF.Claims.get_bound_no_shift
