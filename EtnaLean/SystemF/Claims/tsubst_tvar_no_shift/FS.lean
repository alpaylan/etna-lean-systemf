import EtnaLean.SystemF.Claims.tsubst_tvar_no_shift.BS
import EtnaLean.SystemF.Lib.Preserve
/-!
# SystemF/tsubst_tvar_no_shift: fix soundness and its quantification

The mutation is in `tsubst`, which both halves of the pair call: the step through `substTyp` (type
β-redexes), the checker through `getTyp`'s `TApp` clause. Neither conjunct of FS is trivial.

* **FS-checker: REFUTED** (`fs_checker_refuted`, 4 term nodes, no redex):
  `ΛX<:Top. λf:(∀Y<:Top. X). f [Top]`; the buggy checker gives `f [Top]` the type `TVar 1`.
* **FS-step: REFUTED** (`fs_step_refuted`, 6 term nodes, smallest in an enumeration up to 5 nodes):
  `ΛX<:Top. ΛY<:Top. (ΛZ<:Top. λx:Y. x) [Top]`; the buggy `substTyp` leaves the annotation `Y`
  as `TVar 1` (now `X`). Its type is wrong too, but well scoped, so it is not a member.

Quantification:
* the mutated helper, exactly: `Sb.tsubst T x S = Sf.tsubst T x S ↔ Lib.tcl (x + 1) T`
  (`tsubst_eq_iff`): they differ exactly when `T` has a free variable above the substituted one;
* a clean input condition `annotsClosed t` (every type annotation in `t` is a closed type):
  it gives the pair equal (`fs_of_annotsClosed`) and also the reduct's check, so P and Pf agree
  (`prop_eq_of_annotsClosed`, the factoring); members violate it (`annotsClosed_of_member`, b ⊆ ¬r);
  it is not exact (`annotsOpen_agree`, `masked_witness`).
-/

namespace SystemF.Claims.tsubst_tvar_no_shift
open SystemF Typ Term Env

/-! ## FS refuted -/

/-- `ΛX<:Top. λf:(∀Y<:Top. X). f [Top]`. -/
def fsCheckerWitness : Input := ⟨TAbs Top (Abs (All Top (TVar 1)) (TApp (Var 0) Top))⟩

/-- **FS-checker: REFUTED.** -/
theorem fs_checker_refuted : Valid fsCheckerWitness ∧ member fsCheckerWitness = false ∧
    Sb.getTyp 40 .Empty fsCheckerWitness.t ≠ Sf.getTyp 40 .Empty fsCheckerWitness.t := by
  unfold Valid; decide

/-- `ΛX<:Top. ΛY<:Top. (ΛZ<:Top. λx:Y. x) [Top]`. -/
def fsStepWitness : Input := ⟨TAbs Top (TAbs Top (TApp (TAbs Top (Abs (TVar 1) (Var 0))) Top))⟩

/-- **FS-step: REFUTED.** -/
theorem fs_step_refuted : Valid fsStepWitness ∧ member fsStepWitness = false ∧
    Sb.pstep fsStepWitness.t ≠ Sf.pstep fsStepWitness.t := by
  unfold Valid; decide

/-- **FS (the conjunction): REFUTED.** -/
theorem fs_refuted : ∃ x, Valid x ∧ member x = false ∧
    ¬ (Sb.pstep x.t = Sf.pstep x.t ∧ Sb.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t) :=
  ⟨fsCheckerWitness, fs_checker_refuted.1, fs_checker_refuted.2.1, fun h => fs_checker_refuted.2.2 h.2⟩

/-! ## The mutated helper, exactly -/

/-- The buggy and the base `tsubst T x S` differ exactly when `T` has a free type variable above
`x` (the base code decrements it, the buggy code does not). -/
theorem tsubst_eq_iff (T : Typ) (x : Nat) (S : Typ) :
    Sb.tsubst T x S = Sf.tsubst T x S ↔ Lib.tcl (x + 1) T = true := by
  induction T generalizing x S with
  | Top => simp [Sb_tsubst_tvar_no_shift.tsubst, Impl.tsubst, Lib.tcl]
  | TVar y =>
    simp only [Sb_tsubst_tvar_no_shift.tsubst, Impl.tsubst, Lib.tcl, decide_eq_true_eq]
    by_cases h1 : y < x
    · simp [h1]; omega
    · by_cases h2 : y = x
      · simp [h2]
      · simp only [h1, h2, ite_false, Typ.TVar.injEq]; omega
  | Arr a b iha ihb =>
    simp [Sb_tsubst_tvar_no_shift.tsubst, Impl.tsubst, Lib.tcl, iha, ihb]
  | All a b iha ihb =>
    simp [Sb_tsubst_tvar_no_shift.tsubst, Impl.tsubst, Lib.tcl, tshift_eq, iha, ihb,
      Nat.add_comm 1 x]

/-! ## A clean sufficient condition: closed annotations -/

/-- Every type annotation of the term (`Abs` and `TAbs` annotations, `TApp` arguments) is a closed
type: it mentions no type variable bound outside it. -/
def annotsClosed : Term → Bool
  | Var _ => true
  | Abs ty b => Lib.tcl 0 ty && annotsClosed b
  | App a b => annotsClosed a && annotsClosed b
  | TAbs ty b => Lib.tcl 0 ty && annotsClosed b
  | TApp a ty => annotsClosed a && Lib.tcl 0 ty

/-- Every type in the environment is closed. -/
def envClosed : Env → Bool
  | .Empty => true
  | EVar e ty => Lib.tcl 0 ty && envClosed e
  | EBound e ty => Lib.tcl 0 ty && envClosed e

theorem envClosed_empty : envClosed .Empty = true := rfl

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

theorem sb_tsubst_of_tcl {x : Nat} {T : Typ} (S : Typ) (h : Lib.tcl 0 T = true) :
    Sb.tsubst T x S = T := by
  rw [(tsubst_eq_iff T x S).mpr (Lib.tcl_mono h (Nat.zero_le _)), tsubst_of_tcl S h (Nat.zero_le _)]

theorem shiftTyp_of_annotsClosed {t : Term} (h : annotsClosed t = true) (k : Nat) :
    Sf.shiftTyp k t = t := by
  induction t generalizing k with
  | Var _ => rfl
  | App a b iha ihb =>
    simp only [annotsClosed, Bool.and_eq_true] at h
    simp [Impl.shiftTyp, iha h.1, ihb h.2]
  | Abs ty b ih | TAbs ty b ih =>
    simp only [annotsClosed, Bool.and_eq_true] at h
    simp [Impl.shiftTyp, ih h.2, tshift_of_tcl h.1 (Nat.zero_le k)]
  | TApp a ty ih =>
    simp only [annotsClosed, Bool.and_eq_true] at h
    simp [Impl.shiftTyp, ih h.1, tshift_of_tcl h.2 (Nat.zero_le k)]

theorem annotsClosed_shift (c : Int) (t : Term) : annotsClosed (Sf.shift c t) = annotsClosed t := by
  induction t generalizing c with
  | Var y => simp only [Impl.shift]; split <;> rfl
  | _ => simp_all [Impl.shift, annotsClosed]

theorem annotsClosed_subst {t t' : Term} (x : Nat) (h : annotsClosed t = true)
    (h' : annotsClosed t' = true) : annotsClosed (Sf.subst t x t') = true := by
  induction t generalizing x t' with
  | Var y => simp only [Impl.subst]; split <;> (try split) <;> simp_all [annotsClosed]
  | Abs ty b ih =>
    simp only [annotsClosed, Bool.and_eq_true] at h
    have := ih (t' := Sf.shift 0 t') (1 + x) h.2 (by rw [annotsClosed_shift]; exact h')
    simp [Impl.subst, annotsClosed, h.1, this]
  | TAbs ty b ih =>
    simp only [annotsClosed, Bool.and_eq_true] at h
    have := ih (t' := Sf.shiftTyp 0 t') x h.2 (by rw [shiftTyp_of_annotsClosed h']; exact h')
    simp [Impl.subst, annotsClosed, h.1, this]
  | _ => simp_all [Impl.subst, annotsClosed]

theorem substTyp_of_annotsClosed {t : Term} (x : Nat) (S : Typ) (h : annotsClosed t = true) :
    Sf.substTyp t x S = t := by
  induction t generalizing x S <;>
    simp_all [annotsClosed, Impl.substTyp, tsubst_of_tcl _ _ (Nat.zero_le _)]

theorem sb_substTyp_of_annotsClosed {t : Term} (x : Nat) (S : Typ) (h : annotsClosed t = true) :
    Sb.substTyp t x S = t := by
  induction t generalizing x S <;>
    simp_all [annotsClosed, Sb_tsubst_tvar_no_shift.substTyp, sb_tsubst_of_tcl]

theorem fromMaybe_eq {α : Type} : @Sb.fromMaybe α = @Sf.fromMaybe α := by
  funext a o; cases o <;> rfl

theorem fromMaybe_annotsClosed {t : Term} (h : annotsClosed t = true)
    (hs : ∀ t', Sf.pstep t = some t' → annotsClosed t' = true) :
    annotsClosed (Sf.fromMaybe t (Sf.pstep t)) = true := by
  cases hp : Sf.pstep t with
  | none => exact h
  | some t' => exact hs t' hp

/-- The base step keeps annotations closed. -/
theorem annotsClosed_pstep {t : Term} (h : annotsClosed t = true) :
    ∀ t', Sf.pstep t = some t' → annotsClosed t' = true := by
  induction t with
  | Var _ => intro t' hs; simp [Impl.pstep] at hs
  | Abs ty b ih =>
    intro t' hs
    simp only [annotsClosed, Bool.and_eq_true] at h
    obtain ⟨b', hb, rfl⟩ := Lib.pstep_abs_some hs
    simp [annotsClosed, h.1, ih h.2 b' hb]
  | TAbs ty b ih =>
    intro t' hs
    simp only [annotsClosed, Bool.and_eq_true] at h
    obtain ⟨b', hb, rfl⟩ := Lib.pstep_tabs_some hs
    simp [annotsClosed, h.1, ih h.2 b' hb]
  | App t1 t2 ih1 ih2 =>
    intro t' hs
    simp only [annotsClosed, Bool.and_eq_true] at h
    by_cases habs : ∃ a b, t1 = Abs a b
    · obtain ⟨a, b, rfl⟩ := habs
      rw [Impl.pstep.eq_2] at hs
      cases hs
      simp only [annotsClosed, Bool.and_eq_true] at h
      refine annotsClosed_subst 0 (fromMaybe_annotsClosed h.1.2 fun b' hb => ?_)
        (fromMaybe_annotsClosed h.2 (ih2 h.2))
      have := ih1 (by simp [annotsClosed, h.1.1, h.1.2]) (Abs a b') (by simp [Impl.pstep, hb])
      simp only [annotsClosed, Bool.and_eq_true] at this
      exact this.2
    · rw [Lib.pstep_app_some (fun a b hab => habs ⟨a, b, hab⟩) hs]
      simp [annotsClosed, fromMaybe_annotsClosed h.1 (ih1 h.1), fromMaybe_annotsClosed h.2 (ih2 h.2)]
  | TApp t ty ih =>
    intro t' hs
    simp only [annotsClosed, Bool.and_eq_true] at h
    by_cases habs : ∃ a b, t = TAbs a b
    · obtain ⟨a, b, rfl⟩ := habs
      rw [Impl.pstep.eq_5] at hs
      cases hs
      simp only [annotsClosed, Bool.and_eq_true] at h
      have hb : annotsClosed (Sf.fromMaybe b (Sf.pstep b)) = true := by
        refine fromMaybe_annotsClosed h.1.2 fun b' hb => ?_
        have := ih (by simp [annotsClosed, h.1.1, h.1.2]) (TAbs a b') (by simp [Impl.pstep, hb])
        simp only [annotsClosed, Bool.and_eq_true] at this
        exact this.2
      rw [substTyp_of_annotsClosed _ _ hb]; exact hb
    · obtain ⟨b', hb, rfl⟩ := Lib.pstep_tapp_some (fun a b hab => habs ⟨a, b, hab⟩) hs
      simp [annotsClosed, h.2, ih h.1 b' hb]

theorem bind_abs_inj {o1 o2 : Option Term} {a : Typ}
    (h : (o1.bind fun t => some (Abs a t)) = o2.bind fun t => some (Abs a t)) : o1 = o2 := by
  cases o1 <;> cases o2 <;> simp_all

theorem bind_tabs_inj {o1 o2 : Option Term} {a : Typ}
    (h : (o1.bind fun t => some (TAbs a t)) = o2.bind fun t => some (TAbs a t)) : o1 = o2 := by
  cases o1 <;> cases o2 <;> simp_all

/-- On closed annotations the buggy step is the base step. -/
theorem pstep_agree {t : Term} (h : annotsClosed t = true) : Sb.pstep t = Sf.pstep t := by
  induction t with
  | Var _ => rfl
  | Abs ty b ih =>
    simp only [annotsClosed, Bool.and_eq_true] at h
    rw [Sb_tsubst_tvar_no_shift.pstep.eq_1, Impl.pstep.eq_1, ih h.2]
  | TAbs ty b ih =>
    simp only [annotsClosed, Bool.and_eq_true] at h
    rw [Sb_tsubst_tvar_no_shift.pstep.eq_4, Impl.pstep.eq_4, ih h.2]
  | App t1 t2 ih1 ih2 =>
    simp only [annotsClosed, Bool.and_eq_true] at h
    by_cases habs : ∃ a b, t1 = Abs a b
    · obtain ⟨a, b, rfl⟩ := habs
      have hb : Sb.pstep b = Sf.pstep b := by
        have := ih1 h.1
        rw [Sb_tsubst_tvar_no_shift.pstep.eq_1, Impl.pstep.eq_1] at this
        exact bind_abs_inj this
      rw [Sb_tsubst_tvar_no_shift.pstep.eq_2, Impl.pstep.eq_2, hb, ih2 h.2, subst_eq, fromMaybe_eq]
    · have hne : ∀ a b, t1 = Abs a b → False := fun a b hab => habs ⟨a, b, hab⟩
      rw [Sb_tsubst_tvar_no_shift.pstep.eq_3 _ _ hne, Impl.pstep.eq_3 _ _ hne, ih1 h.1, ih2 h.2,
        fromMaybe_eq]
      cases Sf.pstep t1 <;> cases Sf.pstep t2 <;> rfl
  | TApp t ty ih =>
    simp only [annotsClosed, Bool.and_eq_true] at h
    by_cases habs : ∃ a b, t = TAbs a b
    · obtain ⟨a, b, rfl⟩ := habs
      have hb : Sb.pstep b = Sf.pstep b := by
        have := ih h.1
        rw [Sb_tsubst_tvar_no_shift.pstep.eq_4, Impl.pstep.eq_4] at this
        exact bind_tabs_inj this
      simp only [annotsClosed, Bool.and_eq_true] at h
      have hc : annotsClosed (Sf.fromMaybe b (Sf.pstep b)) = true := by
        refine fromMaybe_annotsClosed h.1.2 fun b' hb' => ?_
        have := annotsClosed_pstep (t := TAbs a b) (by simp [annotsClosed, h.1.1, h.1.2]) (TAbs a b')
          (by simp [Impl.pstep, hb'])
        simp only [annotsClosed, Bool.and_eq_true] at this
        exact this.2
      rw [Sb_tsubst_tvar_no_shift.pstep.eq_5, Impl.pstep.eq_5, hb, fromMaybe_eq,
        sb_substTyp_of_annotsClosed _ _ hc, substTyp_of_annotsClosed _ _ hc]
    · have hne : ∀ a b, t = TAbs a b → False := fun a b hab => habs ⟨a, b, hab⟩
      rw [Sb_tsubst_tvar_no_shift.pstep.eq_6 _ _ hne, Impl.pstep.eq_6 _ _ hne, ih h.1]

theorem getVar_of_envClosed {e : Env} {x : Nat} {U : Typ} (he : envClosed e = true)
    (h : Sf.getVar e x = some U) : Lib.tcl 0 U = true := by
  induction e generalizing x U with
  | Empty => simp at h
  | EVar e ty ih =>
    simp only [envClosed, Bool.and_eq_true] at he
    cases x with
    | zero => simp at h; subst h; exact he.1
    | succ x => exact ih he.2 (by simpa using h)
  | EBound e ty ih =>
    simp only [envClosed, Bool.and_eq_true] at he
    simp only [Lib.getVar_ebound, Option.map_eq_some_iff] at h
    obtain ⟨U', hU', rfl⟩ := h
    have := ih he.2 hU'
    rw [tshift_of_tcl this (Nat.zero_le _)]; exact this

theorem promoteTVar_of_tcl {n : Nat} {e : Env} {T R : Typ} (hT : Lib.tcl 0 T = true)
    (h : Sf.promoteTVar n e T = some R) : R = T := by
  cases n with
  | zero => simp [Impl.promoteTVar] at h
  | succ n =>
    cases T with
    | TVar y => simp [Lib.tcl] at hT
    | _ => simp only [Impl.promoteTVar] at h; split at h <;> simp_all

/-- The base checker gives closed types to terms with closed annotations in closed environments. -/
theorem getTyp_closed {n : Nat} {t : Term} {e : Env} {T : Typ} (he : envClosed e = true)
    (h : annotsClosed t = true) (hT : Sf.getTyp n e t = some T) : Lib.tcl 0 T = true := by
  induction t generalizing e T with
  | Var x =>
    simp only [Impl.getTyp] at hT
    split at hT
    · exact getVar_of_envClosed he hT
    · simp at hT
  | Abs ty b ih =>
    simp only [annotsClosed, Bool.and_eq_true] at h
    simp only [Impl.getTyp] at hT
    split at hT
    · rename_i T2 hb
      cases hT
      simp [Lib.tcl, h.1, ih (by simp [envClosed, h.1, he]) h.2 hb]
    · simp at hT
  | TAbs ty b ih =>
    simp only [annotsClosed, Bool.and_eq_true] at h
    simp only [Impl.getTyp] at hT
    split at hT
    · rename_i T2 hb
      cases hT
      simp [Lib.tcl, h.1, Lib.tcl_mono (ih (by simp [envClosed, h.1, he]) h.2 hb) (Nat.zero_le 1)]
    · simp at hT
  | App t1 t2 ih1 ih2 =>
    simp only [annotsClosed, Bool.and_eq_true] at h
    simp only [Impl.getTyp] at hT
    split at hT
    · simp at hT
    · rename_i T1 h1
      split at hT
      · rename_i A B hp
        have := promoteTVar_of_tcl (ih1 he h.1 h1) hp
        subst this
        have hc := ih1 he h.1 h1
        simp only [Lib.tcl, Bool.and_eq_true] at hc
        split at hT
        · split at hT
          · cases hT; exact hc.2
          · simp at hT
        · simp at hT
      · simp at hT
  | TApp t1 S ih =>
    simp only [annotsClosed, Bool.and_eq_true] at h
    simp only [Impl.getTyp] at hT
    split at hT
    · rename_i T1 h1
      split at hT
      · rename_i A B hp
        have := promoteTVar_of_tcl (ih he h.1 h1) hp
        subst this
        have hc := ih he h.1 h1
        simp only [Lib.tcl, Bool.and_eq_true] at hc
        split at hT
        · cases hT; exact Lib.tcl_tsubst hc.2 (Nat.le_refl 0) h.2
        · simp at hT
      · simp at hT
    · simp at hT

/-- On closed annotations in a closed environment the buggy checker is the base checker. -/
theorem getTyp_agree (n : Nat) {t : Term} {e : Env} (he : envClosed e = true)
    (h : annotsClosed t = true) : Sb.getTyp n e t = Sf.getTyp n e t := by
  induction t generalizing e with
  | Var x => simp [Sb_tsubst_tvar_no_shift.getTyp, Impl.getTyp, wfEnv_eq, getVar_eq]
  | Abs ty b ih =>
    simp only [annotsClosed, Bool.and_eq_true] at h
    simp only [Sb_tsubst_tvar_no_shift.getTyp, Impl.getTyp]
    rw [ih (by simp [envClosed, h.1, he]) h.2]
    cases Sf.getTyp n (EVar e ty) b <;> rfl
  | TAbs ty b ih =>
    simp only [annotsClosed, Bool.and_eq_true] at h
    simp only [Sb_tsubst_tvar_no_shift.getTyp, Impl.getTyp]
    rw [ih (by simp [envClosed, h.1, he]) h.2]
    cases Sf.getTyp n (EBound e ty) b <;> rfl
  | App t1 t2 ih1 ih2 =>
    simp only [annotsClosed, Bool.and_eq_true] at h
    simp only [Sb_tsubst_tvar_no_shift.getTyp, Impl.getTyp]
    rw [ih1 he h.1, ih2 he h.2, promoteTVar_eq, subCheck_eq]
    cases Sf.getTyp n e t1 with
    | none => rfl
    | some T1 =>
      cases Sf.promoteTVar n e T1 with
      | none => rfl
      | some R =>
        cases R <;> rfl
  | TApp t1 S ih =>
    simp only [annotsClosed, Bool.and_eq_true] at h
    simp only [Sb_tsubst_tvar_no_shift.getTyp, Impl.getTyp]
    rw [ih he h.1, promoteTVar_eq, subCheck_eq]
    cases h1 : Sf.getTyp n e t1 with
    | none => rfl
    | some T1 =>
      dsimp only
      cases hp : Sf.promoteTVar n e T1 with
      | none => rfl
      | some R =>
        have hR := promoteTVar_of_tcl (getTyp_closed he h.1 h1) hp
        have hc := getTyp_closed he h.1 h1
        subst hR
        cases R with
        | All A B =>
          simp only [Lib.tcl, Bool.and_eq_true] at hc
          simp only [(tsubst_eq_iff B 0 S).mpr hc.2]
        | _ => rfl

/-- **FS under closed annotations** (RESTRICTED): the pair agrees. -/
theorem fs_of_annotsClosed (x : Input) (h : annotsClosed x.t = true) :
    Sb.pstep x.t = Sf.pstep x.t ∧ Sb.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  ⟨pstep_agree h, getTyp_agree 40 envClosed_empty h⟩

/-- **Factoring**: under closed annotations the reduct has closed annotations, so the two checkers
also agree on it (`typeCheck`), and the property computes the same on both codes. -/
theorem prop_eq_of_annotsClosed (x : Input) (h : annotsClosed x.t = true) :
    SpecSb_tsubst_tvar_no_shift.prop_SinglePreserve x.t = Spec.prop_SinglePreserve x.t := by
  simp only [SpecSb_tsubst_tvar_no_shift.prop_SinglePreserve, Spec.prop_SinglePreserve,
    getTyp_agree 40 envClosed_empty h, pstep_agree h]
  cases Sf.getTyp 40 .Empty x.t with
  | none => rfl
  | some ty =>
    cases hs : Sf.pstep x.t with
    | none => rfl
    | some t' =>
      simp only [SpecLibSb_tsubst_tvar_no_shift.mtypeCheck, SpecLib.mtypeCheck,
        Sb_tsubst_tvar_no_shift.typeCheck, Impl.typeCheck,
        getTyp_agree 1000 envClosed_empty (annotsClosed_pstep h t' hs), subCheck_eq]
      cases Sf.getTyp 1000 .Empty t' <;> rfl

theorem P_iff_Pf_of_annotsClosed (x : Input) (h : annotsClosed x.t = true) : P x ↔ Pf x := by
  simp only [P, Pf, prop_eq_of_annotsClosed x h]

/-- **b ⊆ ¬r**: every member has an open annotation. -/
theorem annotsClosed_of_member (x : Input) (hm : member x = true) : annotsClosed x.t = false := by
  cases h : annotsClosed x.t with
  | false => rfl
  | true =>
    exfalso
    simp only [member, typeHasFreeTVar, Bool.and_eq_true, getTyp_agree 40 envClosed_empty h] at hm
    obtain ⟨_, hm⟩ := hm
    split at hm
    · rename_i T hT
      rw [typScoped_eq_tcl, getTyp_closed envClosed_empty h hT] at hm
      simp at hm
    · simp at hm

/-! ## How the condition and b relate to the true difference -/

/-- `annotsClosed` is not exact: `ΛX<:Top. λx:X. x` has an open annotation, but no type
application, so nothing calls `tsubst`. -/
theorem annotsOpen_agree :
    let w : Input := ⟨TAbs Top (Abs (TVar 0) (Var 0))⟩
    Valid w ∧ annotsClosed w.t = false ∧
      Sb.pstep w.t = Sf.pstep w.t ∧ Sb.getTyp 40 .Empty w.t = Sf.getTyp 40 .Empty w.t := by
  unfold Valid; decide

/-- Masking, and a reduct-side checker difference: in `ΛX. ΛY. λf:(∀Z<:Top. Y). (λg:Top. g) (f [Top])`
the buggy `tsubst` fires (`f [Top]` gets `X` instead of `Y`), but the argument is compared only
with `Top`, so the pair agrees. The common reduct `ΛX. ΛY. λf:(∀Z<:Top. Y). f [Top]` is typed
differently by the two checkers (both verdicts are `true` here). -/
theorem masked_witness :
    let w : Input :=
      ⟨TAbs Top (TAbs Top (Abs (All Top (TVar 1)) (App (Abs Top (Var 0)) (TApp (Var 0) Top))))⟩
    let r : Term := TAbs Top (TAbs Top (Abs (All Top (TVar 1)) (TApp (Var 0) Top)))
    Valid w ∧ member w = false ∧ annotsClosed w.t = false ∧
      Sb.pstep w.t = Sf.pstep w.t ∧ Sb.getTyp 40 .Empty w.t = Sf.getTyp 40 .Empty w.t ∧
      Sf.pstep w.t = some r ∧ Sb.getTyp 1000 .Empty r ≠ Sf.getTyp 1000 .Empty r ∧
      SpecSb_tsubst_tvar_no_shift.prop_SinglePreserve w.t = some true ∧
      Spec.prop_SinglePreserve w.t = some true := by
  unfold Valid; decide

/-- In ¬b, predicate incompleteness: a valid non-member on which P fails (the blind report's
shortest miss). The step agrees; the checker gives `∀X.∀Y. Y → X` instead of `∀X.∀Y. Y → Y`. -/
theorem miss_witness :
    let w : Input := ⟨TAbs Top (TAbs Top (Abs (TVar 0) (TApp (TAbs Top (Var 0)) Top)))⟩
    Valid w ∧ member w = false ∧ ¬ P w ∧
      Sb.pstep w.t = Sf.pstep w.t ∧ Sb.getTyp 40 .Empty w.t ≠ Sf.getTyp 40 .Empty w.t := by
  unfold Valid P Etna.Holds; decide

/-- In ¬b, collateral change: `fsStepWitness` changes both halves of the pair, consistently, so P
still holds on the buggy code. -/
theorem collateral_witness :
    Valid fsStepWitness ∧ member fsStepWitness = false ∧ P fsStepWitness ∧
      Sb.pstep fsStepWitness.t ≠ Sf.pstep fsStepWitness.t ∧
      Sb.getTyp 40 .Empty fsStepWitness.t ≠ Sf.getTyp 40 .Empty fsStepWitness.t := by
  unfold Valid P Etna.Holds; decide

end SystemF.Claims.tsubst_tvar_no_shift
