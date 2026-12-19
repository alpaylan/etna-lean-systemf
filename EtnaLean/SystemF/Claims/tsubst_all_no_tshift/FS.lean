import EtnaLean.SystemF.Claims.tsubst_all_no_tshift.BS
import EtnaLean.SystemF.Claims.tsubst_all_no_tshift.Bridge
import EtnaLean.SystemF.Lib.Preserve
/-!
# SystemF/tsubst_all_no_tshift: fix soundness and its quantification

The mutation is in `tsubst` (its `All` clause), which both halves of the pair call: the step
through `substTyp` (type β-redexes, on their annotations), the checker through `getTyp`'s `TApp`
clause. Neither conjunct of FS is trivial.

* **FS-checker: REFUTED** (`fs_checker_refuted`, 4 term nodes, no redex):
  `ΛX<:Top. λf:(∀Y<:Top. ∀Z<:Top. Y). f [X]`; the buggy checker gives `f [X]` the type `∀Z. Z`.
* **FS-step: REFUTED** (`fs_step_refuted`, 5 term nodes):
  `ΛX<:Top. (ΛY<:Top. λx:(∀Z<:Top. Y). x) [X]`; the buggy `substTyp` turns the annotation into
  `∀Z. Z`. The body has no `TAbs`, so it is not a member; P still holds (collateral change).

Quantification:
* the mutated helper, exactly (`tsubst_eq_iff`): `Sb.tsubst T x S = Sf.tsubst T x S` iff `S` is
  closed or the substituted variable occurs in `T` only outside every `All` of `T`;
* a clean input condition `tappArgsClosed t` (every type-application argument of `t` is a closed
  type): it gives the pair equal (`fs_of_tappArgsClosed`), and the two checkers also agree on the
  reduct, so P and Pf agree (`prop_eq_of_tappArgsClosed`, the factoring); members violate it
  (`tappArgsClosed_of_member`, b ⊆ ¬r); it is not exact (`inexact_witness`, `masked_witness`).
-/

namespace SystemF.Claims.tsubst_all_no_tshift
open SystemF Typ Term Env
open SystemF.Claims.tsubst_all_no_tshift.BS (shiftN shiftN_zero tshift_shiftN tshift_zero_eq_shiftN)

/-! ## FS refuted -/

/-- `ΛX<:Top. λf:(∀Y<:Top. ∀Z<:Top. Y). f [X]`. -/
def fsCheckerWitness : Input :=
  ⟨TAbs Top (Abs (All Top (All Top (TVar 1))) (TApp (Var 0) (TVar 0)))⟩

/-- **FS-checker: REFUTED.** -/
theorem fs_checker_refuted : Valid fsCheckerWitness ∧ member fsCheckerWitness = false ∧
    Sb.getTyp 40 .Empty fsCheckerWitness.t ≠ Sf.getTyp 40 .Empty fsCheckerWitness.t := by
  unfold Valid; decide

/-- `ΛX<:Top. (ΛY<:Top. λx:(∀Z<:Top. Y). x) [X]`. -/
def fsStepWitness : Input :=
  ⟨TAbs Top (TApp (TAbs Top (Abs (All Top (TVar 1)) (Var 0))) (TVar 0))⟩

/-- **FS-step: REFUTED.** -/
theorem fs_step_refuted : Valid fsStepWitness ∧ member fsStepWitness = false ∧
    Sb.pstep fsStepWitness.t ≠ Sf.pstep fsStepWitness.t := by
  unfold Valid; decide

/-- **FS (the conjunction): REFUTED.** -/
theorem fs_refuted : ∃ x, Valid x ∧ member x = false ∧
    ¬ (Sb.pstep x.t = Sf.pstep x.t ∧ Sb.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t) :=
  ⟨fsStepWitness, fs_step_refuted.1, fs_step_refuted.2.1, fun h => fs_step_refuted.2.2 h.1⟩

/-! ## The mutated helper, exactly -/

/-- `OccAt x d T`: the type variable `TVar x` (index counted at the root of `T`, raised by one
under each `All` body) occurs in `T` under exactly `d` `All` binders of `T`. -/
inductive OccAt : Nat → Nat → Typ → Prop
  | here (x : Nat) : OccAt x 0 (TVar x)
  | arrL {x d : Nat} {a b : Typ} : OccAt x d a → OccAt x d (Arr a b)
  | arrR {x d : Nat} {a b : Typ} : OccAt x d b → OccAt x d (Arr a b)
  | allBnd {x d : Nat} {a b : Typ} : OccAt x d a → OccAt x d (All a b)
  | allBody {x d : Nat} {a b : Typ} : OccAt (1 + x) d b → OccAt x (d + 1) (All a b)

theorem shiftN_add (c a b : Nat) (S : Typ) : shiftN c a (shiftN c b S) = shiftN c (b + a) S := by
  induction S generalizing c with
  | Top => rfl
  | TVar y =>
    by_cases hy : c ≤ y
    · simp [shiftN, hy, show c ≤ y + b by omega, Nat.add_assoc]
    · simp [shiftN, hy]
  | Arr p q ihp ihq => simp [shiftN, ihp, ihq]
  | All p q ihp ihq => simp [shiftN, ihp, ihq]

/-- A shift by `d ≥ 1` fixes exactly the types closed under the cutoff. -/
theorem shiftN_eq_self_iff {d : Nat} (hd : 1 ≤ d) (c : Nat) (S : Typ) :
    shiftN c d S = S ↔ Lib.tcl c S = true := by
  induction S generalizing c with
  | Top => simp [shiftN, Lib.tcl]
  | TVar y =>
    by_cases hy : c ≤ y
    · simp [shiftN, Lib.tcl, hy]; omega
    · simp [shiftN, Lib.tcl, hy]; omega
  | Arr p q ihp ihq => simp [shiftN, Lib.tcl, ihp, ihq]
  | All p q ihp ihq => simp [shiftN, Lib.tcl, ihp, ihq]

/-- The buggy `tsubst T x S1` and the base `tsubst T x S2` agree exactly when, at every occurrence
of the substituted variable under `d` binders of `T`, `S1` is the base code's `↑ᵈ S2`. -/
theorem tsubst_agree_iff (T : Typ) (x : Nat) (S1 S2 : Typ) :
    Sb.tsubst T x S1 = Sf.tsubst T x S2 ↔ ∀ d, OccAt x d T → S1 = shiftN 0 d S2 := by
  induction T generalizing x S2 with
  | Top =>
    simp only [Sb_tsubst_all_no_tshift.tsubst, Impl.tsubst, true_iff]
    intro d h; cases h
  | TVar y =>
    simp only [Sb_tsubst_all_no_tshift.tsubst, Impl.tsubst]
    by_cases hyx : y = x
    · subst hyx
      simp only [Nat.lt_irrefl, ite_false, ite_true]
      constructor
      · intro h d ho; cases ho; simpa [shiftN_zero] using h
      · intro h; simpa [shiftN_zero] using h 0 (OccAt.here y)
    · simp only [hyx, ite_false, true_iff]
      intro d ho; cases ho; exact absurd rfl hyx
  | Arr a b iha ihb =>
    simp only [Sb_tsubst_all_no_tshift.tsubst, Impl.tsubst, Typ.Arr.injEq, iha, ihb]
    constructor
    · rintro ⟨ha, hb⟩ d ho
      cases ho with
      | arrL h => exact ha d h
      | arrR h => exact hb d h
    · intro h; exact ⟨fun d ho => h d (OccAt.arrL ho), fun d ho => h d (OccAt.arrR ho)⟩
  | All a b iha ihb =>
    simp only [Sb_tsubst_all_no_tshift.tsubst, Impl.tsubst, Typ.All.injEq, iha, ihb,
      ← tshift_eq, tshift_zero_eq_shiftN, shiftN_add]
    constructor
    · rintro ⟨ha, hb⟩ d ho
      cases ho with
      | allBnd h => exact ha d h
      | allBody h => rename_i d'; rw [hb d' h, Nat.add_comm]
    · intro h
      exact ⟨fun d ho => h d (OccAt.allBnd ho),
        fun d ho => by rw [h (d + 1) (OccAt.allBody ho), Nat.add_comm]⟩

/-- **The mutated helper, exactly**: the buggy and the base `tsubst T x S` differ exactly when the
substituted variable occurs under an `All` of `T` and `S` is not closed (the base code shifts `S`
under the binder, the buggy code does not). -/
theorem tsubst_eq_iff (T : Typ) (x : Nat) (S : Typ) :
    Sb.tsubst T x S = Sf.tsubst T x S ↔ ∀ d, OccAt x d T → 1 ≤ d → Lib.tcl 0 S = true := by
  rw [tsubst_agree_iff]
  constructor
  · intro h d ho hd; exact (shiftN_eq_self_iff hd 0 S).mp (h d ho).symm
  · intro h d ho
    cases d with
    | zero => exact (shiftN_zero 0 S).symm
    | succ d => exact ((shiftN_eq_self_iff (Nat.succ_pos d) 0 S).mpr (h _ ho (Nat.succ_pos d))).symm

theorem tsubst_agree_of_tcl (T : Typ) (x : Nat) {S : Typ} (h : Lib.tcl 0 S = true) :
    Sb.tsubst T x S = Sf.tsubst T x S :=
  (tsubst_eq_iff T x S).mpr fun _ _ _ => h

/-! ## A clean sufficient condition: closed type-application arguments -/

/-- Every type-application argument of the term (`TApp _ ty`) is a closed type. -/
def tappArgsClosed : Term → Bool
  | Var _ => true
  | Abs _ b => tappArgsClosed b
  | App a b => tappArgsClosed a && tappArgsClosed b
  | TAbs _ b => tappArgsClosed b
  | TApp a ty => tappArgsClosed a && Lib.tcl 0 ty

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

/-- The buggy `substTyp` agrees with the base one on a closed type. -/
theorem substTyp_agree (t : Term) (x : Nat) {S : Typ} (h : Lib.tcl 0 S = true) :
    Sb.substTyp t x S = Sf.substTyp t x S := by
  induction t generalizing x with
  | TAbs ty b ih =>
    simp only [Sb_tsubst_all_no_tshift.substTyp, Impl.substTyp, tsubst_agree_of_tcl _ _ h,
      tshift_eq, tshift_of_tcl h (Nat.zero_le 0), ih]
  | _ => simp_all [Sb_tsubst_all_no_tshift.substTyp, Impl.substTyp, tsubst_agree_of_tcl _ _ h]

theorem fromMaybe_eq {α : Type} : @Sb.fromMaybe α = @Sf.fromMaybe α := by
  funext a o; cases o <;> rfl

theorem bind_abs_inj {o1 o2 : Option Term} {a : Typ}
    (h : (o1.bind fun t => some (Abs a t)) = o2.bind fun t => some (Abs a t)) : o1 = o2 := by
  cases o1 <;> cases o2 <;> simp_all

theorem bind_tabs_inj {o1 o2 : Option Term} {a : Typ}
    (h : (o1.bind fun t => some (TAbs a t)) = o2.bind fun t => some (TAbs a t)) : o1 = o2 := by
  cases o1 <;> cases o2 <;> simp_all

/-- On closed type-application arguments the buggy step is the base step. -/
theorem pstep_agree {t : Term} (h : tappArgsClosed t = true) : Sb.pstep t = Sf.pstep t := by
  induction t with
  | Var _ => rfl
  | Abs ty b ih =>
    simp only [tappArgsClosed] at h
    rw [Sb_tsubst_all_no_tshift.pstep.eq_1, Impl.pstep.eq_1, ih h]
  | TAbs ty b ih =>
    simp only [tappArgsClosed] at h
    rw [Sb_tsubst_all_no_tshift.pstep.eq_4, Impl.pstep.eq_4, ih h]
  | App t1 t2 ih1 ih2 =>
    simp only [tappArgsClosed, Bool.and_eq_true] at h
    by_cases habs : ∃ a b, t1 = Abs a b
    · obtain ⟨a, b, rfl⟩ := habs
      have hb : Sb.pstep b = Sf.pstep b := by
        have := ih1 h.1
        rw [Sb_tsubst_all_no_tshift.pstep.eq_1, Impl.pstep.eq_1] at this
        exact bind_abs_inj this
      rw [Sb_tsubst_all_no_tshift.pstep.eq_2, Impl.pstep.eq_2, hb, ih2 h.2, subst_eq, fromMaybe_eq]
    · have hne : ∀ a b, t1 = Abs a b → False := fun a b hab => habs ⟨a, b, hab⟩
      rw [Sb_tsubst_all_no_tshift.pstep.eq_3 _ _ hne, Impl.pstep.eq_3 _ _ hne, ih1 h.1, ih2 h.2,
        fromMaybe_eq]
      cases Sf.pstep t1 <;> cases Sf.pstep t2 <;> rfl
  | TApp t ty ih =>
    simp only [tappArgsClosed, Bool.and_eq_true] at h
    by_cases habs : ∃ a b, t = TAbs a b
    · obtain ⟨a, b, rfl⟩ := habs
      have hb : Sb.pstep b = Sf.pstep b := by
        have := ih h.1
        rw [Sb_tsubst_all_no_tshift.pstep.eq_4, Impl.pstep.eq_4] at this
        exact bind_tabs_inj this
      rw [Sb_tsubst_all_no_tshift.pstep.eq_5, Impl.pstep.eq_5, hb, fromMaybe_eq,
        substTyp_agree _ _ h.2]
    · have hne : ∀ a b, t = TAbs a b → False := fun a b hab => habs ⟨a, b, hab⟩
      rw [Sb_tsubst_all_no_tshift.pstep.eq_6 _ _ hne, Impl.pstep.eq_6 _ _ hne, ih h.1]

/-- On closed type-application arguments the buggy checker is the base checker (any fuel, any
environment). -/
theorem getTyp_agree (n : Nat) {t : Term} (e : Env) (h : tappArgsClosed t = true) :
    Sb.getTyp n e t = Sf.getTyp n e t := by
  induction t generalizing e with
  | Var x => simp [Sb_tsubst_all_no_tshift.getTyp, Impl.getTyp, wfEnv_eq, getVar_eq]
  | Abs ty b ih =>
    simp only [tappArgsClosed] at h
    simp only [Sb_tsubst_all_no_tshift.getTyp, Impl.getTyp]
    rw [ih _ h]
    cases Sf.getTyp n (EVar e ty) b <;> rfl
  | TAbs ty b ih =>
    simp only [tappArgsClosed] at h
    simp only [Sb_tsubst_all_no_tshift.getTyp, Impl.getTyp]
    rw [ih _ h]
    cases Sf.getTyp n (EBound e ty) b <;> rfl
  | App t1 t2 ih1 ih2 =>
    simp only [tappArgsClosed, Bool.and_eq_true] at h
    simp only [Sb_tsubst_all_no_tshift.getTyp, Impl.getTyp]
    rw [ih1 _ h.1, ih2 _ h.2, promoteTVar_eq, subCheck_eq]
    cases Sf.getTyp n e t1 with
    | none => rfl
    | some T1 =>
      cases Sf.promoteTVar n e T1 with
      | none => rfl
      | some R => cases R <;> rfl
  | TApp t1 S ih =>
    simp only [tappArgsClosed, Bool.and_eq_true] at h
    simp only [Sb_tsubst_all_no_tshift.getTyp, Impl.getTyp]
    rw [ih _ h.1, promoteTVar_eq, subCheck_eq]
    cases Sf.getTyp n e t1 with
    | none => rfl
    | some T1 =>
      dsimp only
      cases Sf.promoteTVar n e T1 with
      | none => rfl
      | some R =>
        cases R with
        | All A B => simp only [tsubst_agree_of_tcl B 0 h.2]
        | _ => rfl

/-! ### The base step keeps type-application arguments closed -/

theorem tappArgsClosed_shift (c : Int) (t : Term) :
    tappArgsClosed (Sf.shift c t) = tappArgsClosed t := by
  induction t generalizing c with
  | Var y => simp only [Impl.shift]; split <;> rfl
  | _ => simp_all [Impl.shift, tappArgsClosed]

theorem tappArgsClosed_shiftTyp (k : Nat) {t : Term} (h : tappArgsClosed t = true) :
    tappArgsClosed (Sf.shiftTyp k t) = true := by
  induction t generalizing k with
  | TApp a ty ih =>
    simp only [tappArgsClosed, Bool.and_eq_true] at h
    simp [Impl.shiftTyp, tappArgsClosed, ih _ h.1, tshift_of_tcl h.2 (Nat.zero_le k), h.2]
  | _ => simp_all [Impl.shiftTyp, tappArgsClosed]

theorem tappArgsClosed_subst {t t' : Term} (x : Nat) (h : tappArgsClosed t = true)
    (h' : tappArgsClosed t' = true) : tappArgsClosed (Sf.subst t x t') = true := by
  induction t generalizing x t' with
  | Var y => simp only [Impl.subst]; split <;> (try split) <;> simp_all [tappArgsClosed]
  | Abs ty b ih =>
    simp only [tappArgsClosed] at h
    simp [Impl.subst, tappArgsClosed,
      ih (t' := Sf.shift 0 t') (1 + x) h (by rw [tappArgsClosed_shift]; exact h')]
  | TAbs ty b ih =>
    simp only [tappArgsClosed] at h
    simp [Impl.subst, tappArgsClosed, ih (t' := Sf.shiftTyp 0 t') x h (tappArgsClosed_shiftTyp 0 h')]
  | _ => simp_all [Impl.subst, tappArgsClosed]

theorem tappArgsClosed_substTyp {t : Term} (x : Nat) (S : Typ) (h : tappArgsClosed t = true) :
    tappArgsClosed (Sf.substTyp t x S) = true := by
  induction t generalizing x S with
  | TApp a ty ih =>
    simp only [tappArgsClosed, Bool.and_eq_true] at h
    simp [Impl.substTyp, tappArgsClosed, ih _ _ h.1, tsubst_of_tcl S h.2 (Nat.zero_le x), h.2]
  | _ => simp_all [Impl.substTyp, tappArgsClosed]

theorem fromMaybe_tappArgsClosed {t : Term} (h : tappArgsClosed t = true)
    (hs : ∀ t', Sf.pstep t = some t' → tappArgsClosed t' = true) :
    tappArgsClosed (Sf.fromMaybe t (Sf.pstep t)) = true := by
  cases hp : Sf.pstep t with
  | none => exact h
  | some t' => exact hs t' hp

theorem tappArgsClosed_pstep {t : Term} (h : tappArgsClosed t = true) :
    ∀ t', Sf.pstep t = some t' → tappArgsClosed t' = true := by
  induction t with
  | Var _ => intro t' hs; simp [Impl.pstep] at hs
  | Abs ty b ih =>
    intro t' hs
    obtain ⟨b', hb, rfl⟩ := Lib.pstep_abs_some hs
    exact ih h b' hb
  | TAbs ty b ih =>
    intro t' hs
    obtain ⟨b', hb, rfl⟩ := Lib.pstep_tabs_some hs
    exact ih h b' hb
  | App t1 t2 ih1 ih2 =>
    intro t' hs
    simp only [tappArgsClosed, Bool.and_eq_true] at h
    by_cases habs : ∃ a b, t1 = Abs a b
    · obtain ⟨a, b, rfl⟩ := habs
      rw [Impl.pstep.eq_2] at hs
      cases hs
      refine tappArgsClosed_subst 0 (fromMaybe_tappArgsClosed h.1 fun b' hb => ?_)
        (fromMaybe_tappArgsClosed h.2 (ih2 h.2))
      exact ih1 h.1 (Abs a b') (by simp [Impl.pstep, hb])
    · rw [Lib.pstep_app_some (fun a b hab => habs ⟨a, b, hab⟩) hs]
      simp [tappArgsClosed, fromMaybe_tappArgsClosed h.1 (ih1 h.1),
        fromMaybe_tappArgsClosed h.2 (ih2 h.2)]
  | TApp t ty ih =>
    intro t' hs
    simp only [tappArgsClosed, Bool.and_eq_true] at h
    by_cases habs : ∃ a b, t = TAbs a b
    · obtain ⟨a, b, rfl⟩ := habs
      rw [Impl.pstep.eq_5] at hs
      cases hs
      exact tappArgsClosed_substTyp 0 ty (fromMaybe_tappArgsClosed h.1 fun b' hb =>
        ih h.1 (TAbs a b') (by simp [Impl.pstep, hb]))
    · obtain ⟨b', hb, rfl⟩ := Lib.pstep_tapp_some (fun a b hab => habs ⟨a, b, hab⟩) hs
      simp [tappArgsClosed, h.2, ih h.1 b' hb]

/-- **FS under closed type-application arguments** (RESTRICTED): the pair agrees. -/
theorem fs_of_tappArgsClosed (x : Input) (h : tappArgsClosed x.t = true) :
    Sb.pstep x.t = Sf.pstep x.t ∧ Sb.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  ⟨pstep_agree h, getTyp_agree 40 .Empty h⟩

/-- **Factoring**: under the condition the reduct also has closed type-application arguments, so
the two checkers agree on it too (`typeCheck`), and the property computes the same on both codes.
So there is no reduct-side checker difference under the condition. -/
theorem prop_eq_of_tappArgsClosed (x : Input) (h : tappArgsClosed x.t = true) :
    SpecSb_tsubst_all_no_tshift.prop_SinglePreserve x.t = SpecSf.prop_SinglePreserve x.t := by
  simp only [SpecSb_tsubst_all_no_tshift.prop_SinglePreserve, Spec.prop_SinglePreserve,
    getTyp_agree 40 .Empty h, pstep_agree h]
  cases Sf.getTyp 40 .Empty x.t with
  | none => rfl
  | some ty =>
    cases hs : Sf.pstep x.t with
    | none => rfl
    | some t' =>
      simp only [SpecLibSb_tsubst_all_no_tshift.mtypeCheck, SpecLib.mtypeCheck,
        Sb_tsubst_all_no_tshift.typeCheck, Impl.typeCheck,
        getTyp_agree 1000 .Empty (tappArgsClosed_pstep h t' hs), subCheck_eq]
      cases Sf.getTyp 1000 .Empty t' <;> rfl

theorem P_iff_Pf_of_tappArgsClosed (x : Input) (h : tappArgsClosed x.t = true) : P x ↔ Pf x := by
  simp only [P, Pf, prop_eq_of_tappArgsClosed x h]

/-! ### b ⊆ ¬r -/

theorem hasFreeAt_false_of_tcl {c : Nat} {pos : Bool} {A : Typ} (h : Lib.tcl c A = true) :
    hasFreeAt c pos A = false := by
  induction A generalizing c pos with
  | Top => rfl
  | TVar m => simp only [Lib.tcl, decide_eq_true_eq] at h; simp [hasFreeAt]; omega
  | Arr a b iha ihb =>
    simp only [Lib.tcl, Bool.and_eq_true] at h
    simp [hasFreeAt, iha h.1, ihb h.2]
  | All a b iha ihb =>
    simp only [Lib.tcl, Bool.and_eq_true] at h
    simp [hasFreeAt, iha h.1, ihb h.2]

theorem resultHit_false_of_tcl {A : Typ} (h : Lib.tcl 0 A = true) (nt xs : Nat) :
    ∀ (v : Nat) (pos : Bool) (e : Nat) (ty : Typ), resultHit A nt xs v pos e ty = false
  | _, _, _, Top => rfl
  | v, pos, e, TVar y => by
    simp [resultHit, hasFreeAt_false_of_tcl (Lib.tcl_mono h (Nat.zero_le _))]
  | v, pos, e, Arr a b => by
    simp [resultHit, resultHit_false_of_tcl h nt xs v (!pos) e a, resultHit_false_of_tcl h nt xs v pos e b]
  | v, pos, e, All a b => by
    simp [resultHit, resultHit_false_of_tcl h nt xs v (!pos) e a,
      resultHit_false_of_tcl h nt xs (v + 1) pos (e + 1) b]

theorem bodyHit_false_of_tcl {A : Typ} (h : Lib.tcl 0 A = true) :
    ∀ (t : Term) (aa : List (Typ × Nat)) (tb : List Typ) (nt : Nat), bodyHit A aa tb nt t = false
  | Abs ann t, aa, tb, nt => by
    simp [bodyHit, annHit, hasFreeAt_false_of_tcl h, bodyHit_false_of_tcl h t]
  | TAbs bnd t, aa, tb, nt => by
    simp [bodyHit, annHit, hasFreeAt_false_of_tcl h, bodyHit_false_of_tcl h t]
  | Var j, aa, tb, nt => by
    rw [bodyHit.eq_3 _ _ _ _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)]
    split
    · exact resultHit_false_of_tcl h _ _ _ _ _ _
    · rfl
  | App a b, aa, tb, nt => by
    rw [bodyHit.eq_3 _ _ _ _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)]
    split
    · exact resultHit_false_of_tcl h _ _ _ _ _ _
    · rfl
  | TApp a ty, aa, tb, nt => by
    rw [bodyHit.eq_3 _ _ _ _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)]
    split
    · exact resultHit_false_of_tcl h _ _ _ _ _ _
    · rfl

theorem outerHit_false_of_tappArgsClosed : ∀ (t : Term), tappArgsClosed t = true →
    outerHit t = false
  | Var _, _ => rfl
  | App _ _, _ => rfl
  | Abs _ t, h => by simpa [outerHit] using outerHit_false_of_tappArgsClosed t h
  | TAbs _ t, h => by simpa [outerHit] using outerHit_false_of_tappArgsClosed t h
  | TApp t1 A, h => by
    simp only [tappArgsClosed, Bool.and_eq_true] at h
    cases t1 with
    | TAbs B body => simp [outerHit, bodyHit_false_of_tcl h.2]
    | _ => rfl

/-- **b ⊆ ¬r**: every member has an open type-application argument (its redex's `A`). -/
theorem tappArgsClosed_of_member (x : Input) (hm : member x = true) :
    tappArgsClosed x.t = false := by
  cases h : tappArgsClosed x.t with
  | false => rfl
  | true =>
    have := outerHit_false_of_tappArgsClosed x.t h
    simp [member, this] at hm

/-! ## How the condition and b relate to the true difference -/

/-- `tappArgsClosed` is not exact: in `ΛX<:Top. (ΛY<:Top. λx:Y. x) [X]` the argument `X` is open,
but the body has no `All`, so the pair agrees (and the term is not a member). -/
theorem inexact_witness :
    let w : Input := ⟨TAbs Top (TApp (TAbs Top (Abs (TVar 0) (Var 0))) (TVar 0))⟩
    Valid w ∧ member w = false ∧ tappArgsClosed w.t = false ∧
      Sb.pstep w.t = Sf.pstep w.t ∧ Sb.getTyp 40 .Empty w.t = Sf.getTyp 40 .Empty w.t := by
  unfold Valid; decide

/-- Masking, and a reduct-side checker difference: in
`ΛX<:Top. λf:(∀Y<:Top. ∀Z<:Top. Y). (λg:Top. g) (f [X])` the buggy `tsubst` fires (`f [X]` gets
`∀Z. Z` instead of `∀Z. X`), but the argument is compared only with `Top`, so the pair agrees.
The common reduct `ΛX. λf:(∀Y.∀Z.Y). f [X]` is typed differently by the two checkers (both
verdicts are `true` here). -/
theorem masked_witness :
    let w : Input :=
      ⟨TAbs Top (Abs (All Top (All Top (TVar 1))) (App (Abs Top (Var 0)) (TApp (Var 0) (TVar 0))))⟩
    let r : Term := TAbs Top (Abs (All Top (All Top (TVar 1))) (TApp (Var 0) (TVar 0)))
    Valid w ∧ member w = false ∧ tappArgsClosed w.t = false ∧
      Sb.pstep w.t = Sf.pstep w.t ∧ Sb.getTyp 40 .Empty w.t = Sf.getTyp 40 .Empty w.t ∧
      Sf.pstep w.t = some r ∧ Sb.getTyp 1000 .Empty r ≠ Sf.getTyp 1000 .Empty r ∧
      SpecSb_tsubst_all_no_tshift.prop_SinglePreserve w.t = some true ∧
      SpecSf.prop_SinglePreserve w.t = some true := by
  unfold Valid; decide

/-- In ¬b, predicate incompleteness: a valid non-member on which P fails (the blind report's
shortest miss of group (c): the redex variable sits only in a `TAbs` bound, at a negative
position). The step agrees; the checker differs. -/
theorem miss_witness :
    let w : Input := ⟨TAbs Top (TApp (TAbs (TVar 0) (TAbs Top (TAbs (TVar 1)
      (Abs (Arr Top (TVar 1)) (Var 0))))) (TVar 0))⟩
    Valid w ∧ member w = false ∧ ¬ P w ∧ Pf w ∧
      Sb.pstep w.t = Sf.pstep w.t ∧ Sb.getTyp 40 .Empty w.t ≠ Sf.getTyp 40 .Empty w.t := by
  unfold Valid P Pf Etna.Holds; decide

/-- In ¬b, collateral change: `fsStepWitness` changes both halves of the pair, consistently, so P
still holds on the buggy code. -/
theorem collateral_witness :
    Valid fsStepWitness ∧ member fsStepWitness = false ∧ P fsStepWitness ∧
      Sb.pstep fsStepWitness.t ≠ Sf.pstep fsStepWitness.t ∧
      Sb.getTyp 40 .Empty fsStepWitness.t ≠ Sf.getTyp 40 .Empty fsStepWitness.t := by
  unfold Valid P Etna.Holds; decide

end SystemF.Claims.tsubst_all_no_tshift
