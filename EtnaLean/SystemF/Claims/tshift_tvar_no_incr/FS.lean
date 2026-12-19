import EtnaLean.SystemF.Claims.tshift_tvar_no_incr.BS
import EtnaLean.SystemF.Lib.Env
/-!
# SystemF/tshift_tvar_no_incr: fix soundness and its quantification

The mutant's `tshift` is the identity. Both halves of the pair call it: the step through
`substTyp` and `tsubst` (type β-redexes) and `subst` (through `shiftTyp`, β-redexes under `TAbs`),
the checker through `getVar`, `getBound` and `tsubst`. Neither conjunct of FS is trivial.

* **FS-checker: REFUTED** (`fs_checker_refuted`, 4 term nodes, no redex):
  `ΛX<:Top. λx:X. ΛY<:Top. x`; the buggy `getVar` does not shift `x : X` over `Y` (type
  `∀X. X → ∀Y. Y` instead of `∀X. X → ∀Y. X`).
* **FS-step: REFUTED** (`fs_step_refuted`, 5 term nodes):
  `ΛX<:Top. (ΛY<:Top. λx:(∀Z<:Top. X). x) [X]`; the buggy `tsubst` does not shift `X` under `∀Z`,
  so the reduct's annotation is `∀Z<:Top. Z` instead of `∀Z<:Top. X`.
Both are the smallest found by enumerating closed terms of up to 6 term nodes, with annotations
from `Top`, `TVar i`, `Top → Top`, `X → X`, `∀Z<:Top. Z`, `∀Z<:Top. X` (a scratch `#eval`, not
part of the proofs).

Quantification (`annotsGood`, a pure input condition): every type annotation of the term
(`Abs`/`TAbs` annotations, `TApp` arguments) is closed and every quantifier bound inside it is
closed (`goodTyp`). Then
* the pair agrees (`fs_of_annotsGood`): no type that the code shifts has a free variable;
* the reduct still satisfies it and the two checkers agree on it, so P and Pf coincide
  (`prop_eq_of_annotsGood`, the factoring lemma, covering the reduct-side checker);
* b ⊆ ¬annotsGood (`annotsGood_false_of_member`): a member's used variable has an open
  annotation.
Closed annotations alone are not enough (`annotsClosed_not_enough`): the buggy `getBound` does not
shift a quantifier's bound that names an outer quantifier, so `subCheck` reads it wrongly.
The condition is not exact (`agree_witness`), and outside it lie predicate misses
(`miss_witness`), collateral changes (`collateral_witness`) and a reduct-side checker difference
with the pair agreeing (`reduct_side_witness`).
-/

namespace SystemF.Claims.tshift_tvar_no_incr
open SystemF Typ Term Env

/-! ## FS refuted -/

/-- `ΛX<:Top. λx:X. ΛY<:Top. x`. -/
def fsCheckerWitness : Input := ⟨TAbs Top (Abs (TVar 0) (TAbs Top (Var 0)))⟩

/-- **FS-checker: REFUTED.** -/
theorem fs_checker_refuted : Valid fsCheckerWitness ∧ member fsCheckerWitness = false ∧
    Sb.getTyp 40 .Empty fsCheckerWitness.t ≠ Sf.getTyp 40 .Empty fsCheckerWitness.t := by
  unfold Valid
  set_option maxRecDepth 20000 in decide

/-- `ΛX<:Top. (ΛY<:Top. λx:(∀Z<:Top. X). x) [X]` (`X` is `TVar 1` under `Y`). -/
def fsStepWitness : Input :=
  ⟨TAbs Top (TApp (TAbs Top (Abs (All Top (TVar 1)) (Var 0))) (TVar 0))⟩

/-- **FS-step: REFUTED.** -/
theorem fs_step_refuted : Valid fsStepWitness ∧ member fsStepWitness = false ∧
    Sb.pstep fsStepWitness.t ≠ Sf.pstep fsStepWitness.t := by
  unfold Valid
  set_option maxRecDepth 20000 in decide

/-- **FS (the conjunction): REFUTED.** -/
theorem fs_refuted : ∃ x, Valid x ∧ member x = false ∧
    ¬ (Sb.pstep x.t = Sf.pstep x.t ∧ Sb.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t) :=
  ⟨fsCheckerWitness, fs_checker_refuted.1, fs_checker_refuted.2.1,
    fun h => fs_checker_refuted.2.2 h.2⟩

/-! ## The condition -/

/-- Every quantifier bound inside the type is a closed type. -/
def boundsClosed : Typ → Bool
  | Top => true
  | TVar _ => true
  | Arr a b => boundsClosed a && boundsClosed b
  | All a b => Lib.tcl 0 a && boundsClosed a && boundsClosed b

/-- A closed type with closed bounds: both `tshift`s leave it and its bounds alone. -/
def goodTyp (T : Typ) : Bool := Lib.tcl 0 T && boundsClosed T

/-- Every type annotation of the term is a `goodTyp`. -/
def annotsGood : Term → Bool
  | Var _ => true
  | Abs a t => goodTyp a && annotsGood t
  | App t1 t2 => annotsGood t1 && annotsGood t2
  | TAbs a t => goodTyp a && annotsGood t
  | TApp t a => annotsGood t && goodTyp a

/-- Every entry of the environment is a `goodTyp`. -/
def envGood : Env → Bool
  | .Empty => true
  | EVar e a => goodTyp a && envGood e
  | EBound e a => goodTyp a && envGood e

/-! ## Types -/

theorem sf_tshift_tcl {k : Nat} {T : Typ} (h : Lib.tcl k T = true) {j : Nat} (hj : k ≤ j) :
    Sf.tshift j T = T := by
  induction T generalizing k j with
  | Top => rfl
  | TVar y =>
    simp only [Lib.tcl, decide_eq_true_eq] at h
    rw [Lib.tshift_tvar, ite_eq_right (by omega)]
  | Arr a b iha ihb =>
    simp only [Lib.tcl, Bool.and_eq_true] at h
    rw [Lib.tshift_arr, iha h.1 hj, ihb h.2 hj]
  | All a b iha ihb =>
    simp only [Lib.tcl, Bool.and_eq_true] at h
    rw [Lib.tshift_all, iha h.1 hj, ihb h.2 (by omega)]

theorem sf_tshift_closed {T : Typ} (h : Lib.tcl 0 T = true) (j : Nat) : Sf.tshift j T = T :=
  sf_tshift_tcl h (Nat.zero_le j)

theorem sf_tsubst_tcl {k : Nat} {T : Typ} (h : Lib.tcl k T = true) {j : Nat} (hj : k ≤ j)
    (S : Typ) : Sf.tsubst T j S = T := by
  induction T generalizing k j S with
  | Top => rfl
  | TVar y =>
    simp only [Lib.tcl, decide_eq_true_eq] at h
    rw [Lib.tsubst_tvar, ite_eq_left (by omega)]
  | Arr a b iha ihb =>
    simp only [Lib.tcl, Bool.and_eq_true] at h
    rw [Lib.tsubst_arr, iha h.1 hj, ihb h.2 hj]
  | All a b iha ihb =>
    simp only [Lib.tcl, Bool.and_eq_true] at h
    rw [Lib.tsubst_all, iha h.1 hj, ihb h.2 (by omega)]

theorem sb_tsubst_tcl {k : Nat} {T : Typ} (h : Lib.tcl k T = true) {j : Nat} (hj : k ≤ j)
    (S : Typ) : Sb.tsubst T j S = T := by
  induction T generalizing k j with
  | Top => rfl
  | TVar y =>
    simp only [Lib.tcl, decide_eq_true_eq] at h
    simp [Sb_tshift_tvar_no_incr.tsubst, show y < j by omega]
  | Arr a b iha ihb =>
    simp only [Lib.tcl, Bool.and_eq_true] at h
    simp [Sb_tshift_tvar_no_incr.tsubst, iha h.1 hj, ihb h.2 hj]
  | All a b iha ihb =>
    simp only [Lib.tcl, Bool.and_eq_true] at h
    simp only [Sb_tshift_tvar_no_incr.tsubst, tshift_id]
    rw [iha h.1 hj, ihb h.2 (by omega)]

/-- With a closed argument the two `tsubst`s agree (the base code's shift of `S` is trivial). -/
theorem tsubst_agree {S : Typ} (hS : Lib.tcl 0 S = true) (T : Typ) (k : Nat) :
    Sf.tsubst T k S = Sb.tsubst T k S := by
  induction T generalizing k with
  | Top => rfl
  | TVar y => rfl
  | Arr a b iha ihb =>
    simp [Sb_tshift_tvar_no_incr.tsubst, Lib.tsubst_arr, iha, ihb]
  | All a b iha ihb =>
    simp only [Lib.tsubst_all, Sb_tshift_tvar_no_incr.tsubst, tshift_id, sf_tshift_closed hS,
      iha, ihb, Nat.add_comm]

theorem goodTyp_tsubst {T S : Typ} (hT : Lib.tcl 1 T = true) (hb : boundsClosed T = true)
    (hS : goodTyp S = true) : goodTyp (Sf.tsubst T 0 S) = true := by
  simp only [goodTyp, Bool.and_eq_true] at hS ⊢
  refine ⟨Lib.tcl_tsubst hT (Nat.le_refl 0) hS.1, ?_⟩
  clear hT
  generalize 0 = k
  induction T generalizing k with
  | Top => rfl
  | TVar y =>
    rw [Lib.tsubst_tvar]
    split
    · rfl
    · split
      · exact hS.2
      · rfl
  | Arr a b iha ihb =>
    simp only [boundsClosed, Bool.and_eq_true] at hb
    simp [Lib.tsubst_arr, boundsClosed, iha hb.1, ihb hb.2]
  | All a b iha ihb =>
    simp only [boundsClosed, Bool.and_eq_true] at hb
    rw [Lib.tsubst_all, sf_tshift_closed hS.1, sf_tsubst_tcl hb.1.1 (Nat.zero_le k)]
    simp [boundsClosed, hb.1.1, hb.1.2, ihb hb.2]

/-! ## Terms and the step -/

theorem sf_shiftTyp_id {t : Term} (h : annotsGood t = true) (x : Nat) : Sf.shiftTyp x t = t := by
  induction t generalizing x with
  | Var _ => rfl
  | Abs a u ih =>
    simp only [annotsGood, goodTyp, Bool.and_eq_true] at h
    simp [Impl.shiftTyp, sf_tshift_closed h.1.1, ih h.2]
  | App t1 t2 ih1 ih2 =>
    simp only [annotsGood, Bool.and_eq_true] at h
    simp [Impl.shiftTyp, ih1 h.1, ih2 h.2]
  | TAbs a u ih =>
    simp only [annotsGood, goodTyp, Bool.and_eq_true] at h
    simp [Impl.shiftTyp, sf_tshift_closed h.1.1, ih h.2]
  | TApp u a ih =>
    simp only [annotsGood, goodTyp, Bool.and_eq_true] at h
    simp [Impl.shiftTyp, sf_tshift_closed h.2.1, ih h.1]

theorem sb_shiftTyp_id (t : Term) (x : Nat) : Sb.shiftTyp x t = t := by
  induction t generalizing x <;> simp [Sb_tshift_tvar_no_incr.shiftTyp, tshift_id, *]

theorem shift_agree (x : Int) (t : Term) : Sf.shift x t = Sb.shift x t := by
  induction t generalizing x <;> simp [Impl.shift, Sb_tshift_tvar_no_incr.shift, *]

theorem annotsGood_shift (x : Int) (t : Term) : annotsGood (Sb.shift x t) = annotsGood t := by
  induction t generalizing x with
  | Var y => simp only [Sb_tshift_tvar_no_incr.shift]; split <;> rfl
  | _ => simp [Sb_tshift_tvar_no_incr.shift, annotsGood, *]

theorem subst_agree (t : Term) (x : Nat) {t' : Term} (h : annotsGood t' = true) :
    Sf.subst t x t' = Sb.subst t x t' := by
  induction t generalizing x t' with
  | Var y => rfl
  | Abs a u ih =>
    simp only [Impl.subst, Sb_tshift_tvar_no_incr.subst, shift_agree]
    rw [ih _ (by rw [annotsGood_shift]; exact h)]
  | App t1 t2 ih1 ih2 => simp [Impl.subst, Sb_tshift_tvar_no_incr.subst, ih1 _ h, ih2 _ h]
  | TAbs a u ih =>
    simp only [Impl.subst, Sb_tshift_tvar_no_incr.subst, sf_shiftTyp_id h, sb_shiftTyp_id]
    rw [ih _ h]
  | TApp u a ih => simp [Impl.subst, Sb_tshift_tvar_no_incr.subst, ih _ h]

theorem annotsGood_subst {t : Term} (ht : annotsGood t = true) (x : Nat) {t' : Term}
    (h : annotsGood t' = true) : annotsGood (Sb.subst t x t') = true := by
  induction t generalizing x t' with
  | Var y =>
    simp only [Sb_tshift_tvar_no_incr.subst]
    split
    · rfl
    · split
      · exact h
      · rfl
  | Abs a u ih =>
    simp only [annotsGood, Bool.and_eq_true] at ht
    simp only [Sb_tshift_tvar_no_incr.subst, annotsGood, ht.1, Bool.true_and]
    exact ih ht.2 _ (by rw [annotsGood_shift]; exact h)
  | App t1 t2 ih1 ih2 =>
    simp only [annotsGood, Bool.and_eq_true] at ht
    simp [Sb_tshift_tvar_no_incr.subst, annotsGood, ih1 ht.1 _ h, ih2 ht.2 _ h]
  | TAbs a u ih =>
    simp only [annotsGood, Bool.and_eq_true] at ht
    simp only [Sb_tshift_tvar_no_incr.subst, annotsGood, ht.1, Bool.true_and, sb_shiftTyp_id]
    exact ih ht.2 _ h
  | TApp u a ih =>
    simp only [annotsGood, Bool.and_eq_true] at ht
    simp [Sb_tshift_tvar_no_incr.subst, annotsGood, ih ht.1 _ h, ht.2]

theorem sf_substTyp_id {t : Term} (h : annotsGood t = true) (k : Nat) (S : Typ) :
    Sf.substTyp t k S = t := by
  induction t generalizing k S with
  | Var _ => rfl
  | Abs a u ih =>
    simp only [annotsGood, goodTyp, Bool.and_eq_true] at h
    simp [Impl.substTyp, sf_tsubst_tcl h.1.1 (Nat.zero_le k), ih h.2]
  | App t1 t2 ih1 ih2 =>
    simp only [annotsGood, Bool.and_eq_true] at h
    simp [Impl.substTyp, ih1 h.1, ih2 h.2]
  | TAbs a u ih =>
    simp only [annotsGood, goodTyp, Bool.and_eq_true] at h
    simp [Impl.substTyp, sf_tsubst_tcl h.1.1 (Nat.zero_le k), ih h.2]
  | TApp u a ih =>
    simp only [annotsGood, goodTyp, Bool.and_eq_true] at h
    simp [Impl.substTyp, sf_tsubst_tcl h.2.1 (Nat.zero_le k), ih h.1]

theorem sb_substTyp_id {t : Term} (h : annotsGood t = true) (k : Nat) (S : Typ) :
    Sb.substTyp t k S = t := by
  induction t generalizing k S with
  | Var _ => rfl
  | Abs a u ih =>
    simp only [annotsGood, goodTyp, Bool.and_eq_true] at h
    simp [Sb_tshift_tvar_no_incr.substTyp, sb_tsubst_tcl h.1.1 (Nat.zero_le k), ih h.2]
  | App t1 t2 ih1 ih2 =>
    simp only [annotsGood, Bool.and_eq_true] at h
    simp [Sb_tshift_tvar_no_incr.substTyp, ih1 h.1, ih2 h.2]
  | TAbs a u ih =>
    simp only [annotsGood, goodTyp, Bool.and_eq_true] at h
    simp [Sb_tshift_tvar_no_incr.substTyp, sb_tsubst_tcl h.1.1 (Nat.zero_le k), ih h.2]
  | TApp u a ih =>
    simp only [annotsGood, goodTyp, Bool.and_eq_true] at h
    simp [Sb_tshift_tvar_no_incr.substTyp, sb_tsubst_tcl h.2.1 (Nat.zero_le k), ih h.1]

theorem fromMaybe_agree (t : Term) (o : Option Term) : Sf.fromMaybe t o = Sb.fromMaybe t o := by
  cases o <;> rfl

theorem annotsGood_fromMaybe {t : Term} (ht : annotsGood t = true) {o : Option Term}
    (ho : ∀ u, o = some u → annotsGood u = true) : annotsGood (Sb.fromMaybe t o) = true := by
  cases o with
  | none => exact ht
  | some u => exact ho u rfl

/-- On `annotsGood` terms the two steps agree, and the step keeps `annotsGood`. -/
theorem pstep_agree (t : Term) (h : annotsGood t = true) :
    Sf.pstep t = Sb.pstep t ∧ ∀ u, Sb.pstep t = some u → annotsGood u = true := by
  induction t with
  | Var _ => exact ⟨rfl, fun u hu => by cases hu⟩
  | Abs a b ih =>
    simp only [annotsGood, Bool.and_eq_true] at h
    obtain ⟨ih1, ih2⟩ := ih h.2
    refine ⟨by rw [Impl.pstep.eq_1, Sb_tshift_tvar_no_incr.pstep.eq_1, ih1], ?_⟩
    intro u hu
    rw [Sb_tshift_tvar_no_incr.pstep.eq_1] at hu
    cases hb : Sb.pstep b with
    | none => rw [hb] at hu; cases hu
    | some b' =>
      rw [hb] at hu; cases hu
      simp [annotsGood, h.1, ih2 b' hb]
  | TAbs a b ih =>
    simp only [annotsGood, Bool.and_eq_true] at h
    obtain ⟨ih1, ih2⟩ := ih h.2
    refine ⟨by rw [Impl.pstep.eq_4, Sb_tshift_tvar_no_incr.pstep.eq_4, ih1], ?_⟩
    intro u hu
    rw [Sb_tshift_tvar_no_incr.pstep.eq_4] at hu
    cases hb : Sb.pstep b with
    | none => rw [hb] at hu; cases hu
    | some b' =>
      rw [hb] at hu; cases hu
      simp [annotsGood, h.1, ih2 b' hb]
  | App t1 t2 ih1 ih2 =>
    simp only [annotsGood, Bool.and_eq_true] at h
    obtain ⟨e1, g1⟩ := ih1 h.1
    obtain ⟨e2, g2⟩ := ih2 h.2
    by_cases habs : ∃ a b, t1 = Abs a b
    · obtain ⟨a, b, rfl⟩ := habs
      simp only [annotsGood, Bool.and_eq_true] at h
      -- the body's step, from the step of `Abs a b`
      have eb : Sf.pstep b = Sb.pstep b := by
        rw [Impl.pstep.eq_1, Sb_tshift_tvar_no_incr.pstep.eq_1] at e1
        cases h1 : Sf.pstep b <;> cases h2 : Sb.pstep b <;> simp_all
      have gb : ∀ u, Sb.pstep b = some u → annotsGood u = true := by
        intro u hu
        have := g1 (Abs a u) (by rw [Sb_tshift_tvar_no_incr.pstep.eq_1, hu]; rfl)
        simp only [annotsGood, Bool.and_eq_true] at this
        exact this.2
      have hg2 := annotsGood_fromMaybe h.2 g2
      refine ⟨?_, ?_⟩
      · rw [Impl.pstep.eq_2, Sb_tshift_tvar_no_incr.pstep.eq_2]
        simp only [eb, e2, fromMaybe_agree]
        rw [subst_agree _ _ hg2]
      · intro u hu
        rw [Sb_tshift_tvar_no_incr.pstep.eq_2] at hu
        cases hu
        exact annotsGood_subst (annotsGood_fromMaybe h.1.2 gb) 0 hg2
    · have hne : ∀ a b, t1 = Abs a b → False := fun a b hab => habs ⟨a, b, hab⟩
      refine ⟨?_, ?_⟩
      · rw [Impl.pstep.eq_3 _ _ hne, Sb_tshift_tvar_no_incr.pstep.eq_3 _ _ hne, e1, e2]
        cases Sb.pstep t1 <;> cases Sb.pstep t2 <;> rfl
      · intro u hu
        rw [Sb_tshift_tvar_no_incr.pstep.eq_3 _ _ hne] at hu
        have f1 := annotsGood_fromMaybe h.1 g1
        have f2 := annotsGood_fromMaybe h.2 g2
        cases hp1 : Sb.pstep t1 <;> cases hp2 : Sb.pstep t2 <;> rw [hp1, hp2] at hu <;>
          rw [hp1] at f1 <;> rw [hp2] at f2 <;> cases hu <;>
          simp only [annotsGood, f1, f2, Bool.and_self]
  | TApp t1 ty ih1 =>
    simp only [annotsGood, Bool.and_eq_true] at h
    obtain ⟨e1, g1⟩ := ih1 h.1
    by_cases habs : ∃ a b, t1 = TAbs a b
    · obtain ⟨a, b, rfl⟩ := habs
      simp only [annotsGood, Bool.and_eq_true] at h
      have eb : Sf.pstep b = Sb.pstep b := by
        rw [Impl.pstep.eq_4, Sb_tshift_tvar_no_incr.pstep.eq_4] at e1
        cases h1 : Sf.pstep b <;> cases h2 : Sb.pstep b <;> simp_all
      have gb : ∀ u, Sb.pstep b = some u → annotsGood u = true := by
        intro u hu
        have := g1 (TAbs a u) (by rw [Sb_tshift_tvar_no_incr.pstep.eq_4, hu]; rfl)
        simp only [annotsGood, Bool.and_eq_true] at this
        exact this.2
      have hgb := annotsGood_fromMaybe h.1.2 gb
      refine ⟨?_, ?_⟩
      · rw [Impl.pstep.eq_5, Sb_tshift_tvar_no_incr.pstep.eq_5]
        simp only [eb, fromMaybe_agree]
        rw [sf_substTyp_id hgb, sb_substTyp_id hgb]
      · intro u hu
        rw [Sb_tshift_tvar_no_incr.pstep.eq_5] at hu
        cases hu
        rw [sb_substTyp_id hgb]; exact hgb
    · have hne : ∀ a b, t1 = TAbs a b → False := fun a b hab => habs ⟨a, b, hab⟩
      refine ⟨by rw [Impl.pstep.eq_6 _ _ hne, Sb_tshift_tvar_no_incr.pstep.eq_6 _ _ hne, e1], ?_⟩
      intro u hu
      rw [Sb_tshift_tvar_no_incr.pstep.eq_6 _ _ hne] at hu
      cases hp : Sb.pstep t1 with
      | none => rw [hp] at hu; cases hu
      | some t1' =>
        rw [hp] at hu; cases hu
        simp [annotsGood, g1 t1' hp, h.2]

/-! ## The checker -/

theorem getBound_isSome_agree (e : Env) (i : Nat) :
    (Sf.getBound e i).isSome = (Sb.getBound e i).isSome := by
  induction e generalizing i with
  | Empty => rfl
  | EVar e a ih => rw [Lib.getBound_evar, getBound_evar, ih]
  | EBound e a ih =>
    cases i with
    | zero => rw [Lib.getBound_ebound_zero, getBound_ebound_zero]; rfl
    | succ i => rw [Lib.getBound_ebound_succ, getBound_ebound_succ, Option.isSome_map, ih]

/-- Well-formedness only asks whether a bound exists, which the mutation does not change. -/
theorem wfTyp_agree (e : Env) (T : Typ) : Sf.wfTyp e T = Sb.wfTyp e T := by
  induction T generalizing e with
  | Top => rfl
  | TVar x =>
    have := getBound_isSome_agree e x
    simp only [Impl.wfTyp, Sb_tshift_tvar_no_incr.wfTyp]
    cases h1 : Impl.getBound e x <;> cases h2 : Sb.getBound e x <;> simp_all
  | Arr a b iha ihb => simp [Impl.wfTyp, Sb_tshift_tvar_no_incr.wfTyp, iha, ihb]
  | All a b iha ihb => simp [Impl.wfTyp, Sb_tshift_tvar_no_incr.wfTyp, iha, ihb]

theorem wfEnv_agree (e : Env) : Sf.wfEnv e = Sb.wfEnv e := by
  induction e <;> simp [Impl.wfEnv, Sb_tshift_tvar_no_incr.wfEnv, wfTyp_agree, *]

theorem goodTyp_tcl {T : Typ} (h : goodTyp T = true) : Lib.tcl 0 T = true := by
  simp only [goodTyp, Bool.and_eq_true] at h; exact h.1

theorem goodTyp_bounds {T : Typ} (h : goodTyp T = true) : boundsClosed T = true := by
  simp only [goodTyp, Bool.and_eq_true] at h; exact h.2

theorem getBound_agree {e : Env} (he : envGood e = true) (i : Nat) :
    Sf.getBound e i = Sb.getBound e i ∧ ∀ b, Sb.getBound e i = some b → goodTyp b = true := by
  induction e generalizing i with
  | Empty => exact ⟨rfl, fun b h => by cases h⟩
  | EVar e a ih =>
    simp only [envGood, Bool.and_eq_true] at he
    rw [Lib.getBound_evar, getBound_evar]; exact ih he.2 i
  | EBound e a ih =>
    simp only [envGood, Bool.and_eq_true] at he
    cases i with
    | zero =>
      rw [Lib.getBound_ebound_zero, getBound_ebound_zero, sf_tshift_closed (goodTyp_tcl he.1)]
      exact ⟨rfl, fun b h => by cases h; exact he.1⟩
    | succ i =>
      obtain ⟨h1, h2⟩ := ih he.2 i
      rw [Lib.getBound_ebound_succ, getBound_ebound_succ, h1]
      refine ⟨?_, h2⟩
      cases hb : Sb.getBound e i with
      | none => rfl
      | some b => simp only [Option.map_some, sf_tshift_closed (goodTyp_tcl (h2 b hb))]

theorem getVar_agree {e : Env} (he : envGood e = true) (j : Nat) :
    Sf.getVar e j = Sb.getVar e j ∧ ∀ T, Sb.getVar e j = some T → goodTyp T = true := by
  induction e generalizing j with
  | Empty => exact ⟨rfl, fun b h => by cases h⟩
  | EVar e a ih =>
    simp only [envGood, Bool.and_eq_true] at he
    cases j with
    | zero => exact ⟨rfl, fun b h => by cases h; exact he.1⟩
    | succ j => rw [Lib.getVar_evar_succ, getVar_evar_succ]; exact ih he.2 j
  | EBound e a ih =>
    simp only [envGood, Bool.and_eq_true] at he
    obtain ⟨h1, h2⟩ := ih he.2 j
    rw [Lib.getVar_ebound, getVar_ebound, h1]
    refine ⟨?_, h2⟩
    cases hb : Sb.getVar e j with
    | none => rfl
    | some b => simp only [Option.map_some, sf_tshift_closed (goodTyp_tcl (h2 b hb))]

theorem promote_agree {e : Env} (he : envGood e = true) (n : Nat) (T : Typ) :
    Sf.promoteTVar n e T = Sb.promoteTVar n e T := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    cases T with
    | TVar k =>
      simp only [Impl.promoteTVar, Sb_tshift_tvar_no_incr.promoteTVar, (getBound_agree he k).1]
      cases Sb.getBound e k <;> simp [ih]
    | _ => simp [Impl.promoteTVar, Sb_tshift_tvar_no_incr.promoteTVar, wfEnv_agree, wfTyp_agree]

theorem promote_good {e : Env} (he : envGood e = true) (n : Nat) {T r : Typ}
    (hT : goodTyp T = true) (h : Sb.promoteTVar n e T = some r) : goodTyp r = true := by
  induction n generalizing T with
  | zero => cases h
  | succ n ih =>
    cases T with
    | TVar k =>
      simp only [Sb_tshift_tvar_no_incr.promoteTVar] at h
      split at h
      · rename_i b hb; exact ih ((getBound_agree he k).2 b hb) h
      · cases h
    | _ => rw [promote_nonvar (by simp) h]; exact hT

theorem subCheck_agree (n : Nat) : ∀ (e : Env) (A B : Typ), envGood e = true →
    boundsClosed A = true → boundsClosed B = true →
    Sf.subCheck n e A B = Sb.subCheck n e A B := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro e A B he hA hB
    have htvar : ∀ x, B ≠ Top → Sf.subCheck (n + 1) e (TVar x) B =
        Sb.subCheck (n + 1) e (TVar x) B := by
      intro x hBt
      cases B with
      | Top => exact absurd rfl hBt
      | _ =>
        simp only [Impl.subCheck, Sb_tshift_tvar_no_incr.subCheck, wfEnv_agree, wfTyp_agree,
          (getBound_agree he x).1]
        cases hb : Sb.getBound e x with
        | none => simp
        | some b =>
          simp only []
          rw [ih e b _ he (goodTyp_bounds ((getBound_agree he x).2 b hb)) hB]
    cases B with
    | Top =>
      cases A <;> simp [Impl.subCheck, Sb_tshift_tvar_no_incr.subCheck, wfEnv_agree, wfTyp_agree]
    | TVar y =>
      cases A with
      | TVar x => exact htvar x (by simp)
      | _ => rfl
    | Arr b1 b2 =>
      cases A with
      | TVar x => exact htvar x (by simp)
      | Arr a1 a2 =>
        simp only [boundsClosed, Bool.and_eq_true] at hA hB
        simp only [Impl.subCheck, Sb_tshift_tvar_no_incr.subCheck]
        rw [ih _ _ _ he hB.1 hA.1, ih _ _ _ he hA.2 hB.2]
      | _ => rfl
    | All b1 b2 =>
      cases A with
      | TVar x => exact htvar x (by simp)
      | All a1 a2 =>
        simp only [boundsClosed, Bool.and_eq_true] at hA hB
        have he' : envGood (EBound e b1) = true := by
          simp [envGood, goodTyp, hB.1.1, hB.1.2, he]
        simp only [Impl.subCheck, Sb_tshift_tvar_no_incr.subCheck]
        rw [ih _ _ _ he hB.1.2 hA.1.2, ih _ _ _ he' hA.2 hB.2]
      | _ => rfl

/-- On `annotsGood` terms in a good environment the two checkers agree, and every type they
compute is good. -/
theorem getTyp_agree (n : Nat) : ∀ (t : Term) (e : Env), envGood e = true → annotsGood t = true →
    Sf.getTyp n e t = Sb.getTyp n e t ∧ ∀ T, Sb.getTyp n e t = some T → goodTyp T = true := by
  intro t
  induction t with
  | Var j =>
    intro e he _
    obtain ⟨h1, h2⟩ := getVar_agree he j
    refine ⟨by simp [Impl.getTyp, Sb_tshift_tvar_no_incr.getTyp, wfEnv_agree, h1], ?_⟩
    intro T hT; exact h2 T (getTyp_var hT)
  | Abs a u ih =>
    intro e he ht
    simp only [annotsGood, Bool.and_eq_true] at ht
    have he' : envGood (EVar e a) = true := by simp [envGood, ht.1, he]
    obtain ⟨h1, h2⟩ := ih (EVar e a) he' ht.2
    refine ⟨?_, ?_⟩
    · simp only [Impl.getTyp, Sb_tshift_tvar_no_incr.getTyp, h1]
      cases Sb.getTyp n (EVar e a) u <;> rfl
    · intro T hT
      obtain ⟨T1, hT1, rfl⟩ := getTyp_abs hT
      have g := h2 T1 hT1
      simp only [goodTyp, Bool.and_eq_true] at g ht
      simp [goodTyp, Lib.tcl, boundsClosed, ht.1, g]
  | TAbs a u ih =>
    intro e he ht
    simp only [annotsGood, Bool.and_eq_true] at ht
    have he' : envGood (EBound e a) = true := by simp [envGood, ht.1, he]
    obtain ⟨h1, h2⟩ := ih (EBound e a) he' ht.2
    refine ⟨?_, ?_⟩
    · simp only [Impl.getTyp, Sb_tshift_tvar_no_incr.getTyp, h1]
      cases Sb.getTyp n (EBound e a) u <;> rfl
    · intro T hT
      obtain ⟨T1, hT1, rfl⟩ := getTyp_tabs hT
      have g := h2 T1 hT1
      simp only [goodTyp, Bool.and_eq_true] at g ht
      simp [goodTyp, Lib.tcl, boundsClosed, ht.1, g, Lib.tcl_mono g.1 (Nat.zero_le 1)]
  | App t1 t2 ih1 ih2 =>
    intro e he ht
    simp only [annotsGood, Bool.and_eq_true] at ht
    obtain ⟨e1, g1⟩ := ih1 e he ht.1
    obtain ⟨e2, g2⟩ := ih2 e he ht.2
    refine ⟨?_, ?_⟩
    · rw [Impl.getTyp.eq_3, Sb_tshift_tvar_no_incr.getTyp.eq_3, e1]
      cases h1 : Sb.getTyp n e t1 with
      | none => rfl
      | some ty1 =>
        simp only []
        rw [promote_agree he]
        cases h2 : Sb.promoteTVar n e ty1 with
        | none => rfl
        | some p =>
          have gp := promote_good he n (g1 ty1 h1) h2
          cases p with
          | Arr ty11 ty12 =>
            simp only []
            rw [e2]
            cases h3 : Sb.getTyp n e t2 with
            | none => rfl
            | some ty2 =>
              simp only [goodTyp, boundsClosed, Bool.and_eq_true] at gp
              simp only []
              rw [subCheck_agree n e ty2 ty11 he (goodTyp_bounds (g2 ty2 h3)) gp.2.1]
          | _ => rfl
    · intro T hT
      obtain ⟨T1, A, hT1, hp⟩ := getTyp_app hT
      have gp := promote_good he n (g1 T1 hT1) hp
      simp only [goodTyp, Lib.tcl, boundsClosed, Bool.and_eq_true] at gp
      simp [goodTyp, gp.1.2, gp.2.2]
  | TApp t1 ty ih1 =>
    intro e he ht
    simp only [annotsGood, Bool.and_eq_true] at ht
    obtain ⟨e1, g1⟩ := ih1 e he ht.1
    refine ⟨?_, ?_⟩
    · rw [Impl.getTyp.eq_5, Sb_tshift_tvar_no_incr.getTyp.eq_5, e1]
      cases h1 : Sb.getTyp n e t1 with
      | none => rfl
      | some ty1 =>
        simp only []
        rw [promote_agree he]
        cases h2 : Sb.promoteTVar n e ty1 with
        | none => rfl
        | some p =>
          have gp := promote_good he n (g1 ty1 h1) h2
          cases p with
          | All ty11 ty12 =>
            simp only [goodTyp, boundsClosed, Bool.and_eq_true] at gp
            simp only []
            rw [subCheck_agree n e ty ty11 he (goodTyp_bounds ht.2) gp.2.1.2,
              tsubst_agree (goodTyp_tcl ht.2)]
          | _ => rfl
    · intro T hT
      obtain ⟨T1, A, B, hT1, hp, rfl⟩ := getTyp_tapp hT
      have gp := promote_good he n (g1 T1 hT1) hp
      simp only [goodTyp, Lib.tcl, boundsClosed, Bool.and_eq_true] at gp
      rw [← tsubst_agree (goodTyp_tcl ht.2)]
      exact goodTyp_tsubst gp.1.2 gp.2.2 ht.2

theorem typeCheck_agree {e : Env} (he : envGood e = true) {t : Term} (ht : annotsGood t = true)
    {T : Typ} (hT : boundsClosed T = true) : Sf.typeCheck e t T = Sb.typeCheck e t T := by
  obtain ⟨h1, h2⟩ := getTyp_agree 1000 t e he ht
  simp only [Impl.typeCheck, Sb_tshift_tvar_no_incr.typeCheck, h1]
  cases h : Sb.getTyp 1000 e t with
  | none => rfl
  | some ty' => exact subCheck_agree 1000 e ty' T he (goodTyp_bounds (h2 ty' h)) hT

/-! ## FS restricted, and the factoring lemma -/

/-- Under `annotsGood` the pair agrees. -/
theorem fs_of_annotsGood (x : Input) (h : annotsGood x.t = true) :
    Sb.pstep x.t = Sf.pstep x.t ∧ Sb.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  ⟨(pstep_agree x.t h).1.symm, (getTyp_agree 40 x.t .Empty rfl h).1.symm⟩

/-- **Factoring lemma**: under `annotsGood` the property itself agrees, reduct check included
(the reduct is `annotsGood`, and the two checkers agree on it). -/
theorem prop_eq_of_annotsGood (t : Term) (h : annotsGood t = true) :
    SpecSb_tshift_tvar_no_incr.prop_SinglePreserve t = Spec.prop_SinglePreserve t := by
  obtain ⟨e1, g1⟩ := getTyp_agree 40 t .Empty rfl h
  obtain ⟨s1, s2⟩ := pstep_agree t h
  simp only [SpecSb_tshift_tvar_no_incr.prop_SinglePreserve, Spec.prop_SinglePreserve, e1, s1]
  cases hT : Sb.getTyp 40 .Empty t with
  | none => rfl
  | some T =>
    simp only [SpecLibSb_tshift_tvar_no_incr.mtypeCheck, SpecLib.mtypeCheck]
    cases hs : Sb.pstep t with
    | none => rfl
    | some u =>
      simp only []
      rw [typeCheck_agree rfl (s2 u hs) (goodTyp_bounds (g1 T hT))]

theorem P_iff_Pf_of_annotsGood (x : Input) (h : annotsGood x.t = true) : P x ↔ Pf x := by
  unfold P Pf
  rw [prop_eq_of_annotsGood x.t h]

/-! ## b ⊆ ¬annotsGood -/

/-- A closed type has no leaf that b can mark: every leaf b marks names a binder outside the
type (`hleaf`). -/
theorem someLeaf_closed (leaf : Bool → Nat → Nat → List Typ → Bool) (bs : List Typ) (c : Nat)
    (hleaf : ∀ co n p L, leaf co n p L = true → p + c ≤ n) :
    ∀ (T : Typ) co q path, Lib.tcl (q + c) T = true → someLeaf leaf bs T co q path = false := by
  intro T
  induction T with
  | Top => intros; rfl
  | TVar n =>
    intro co q path h
    simp only [Lib.tcl, decide_eq_true_eq] at h
    simp only [someLeaf]
    cases hl : leaf co n q (path ++ bs) with
    | false => rfl
    | true => have := hleaf _ _ _ _ hl; omega
  | Arr a b iha ihb =>
    intro co q path h
    simp only [Lib.tcl, Bool.and_eq_true] at h
    simp [someLeaf, iha _ q path h.1, ihb _ q path h.2]
  | All a b iha ihb =>
    intro co q path h
    simp only [Lib.tcl, Bool.and_eq_true] at h
    have h2 : Lib.tcl (q + 1 + c) b = true := by rw [show q + 1 + c = q + c + 1 by omega]; exact h.2
    simp [someLeaf, iha _ q path h.1, ihb _ (q + 1) _ h2]

theorem innerLeafFails_le (s : Typ) (d m : Nat) (co : Bool) (n p : Nat) (L : List Typ)
    (h : innerLeafFails s d m co n p L = true) : p + 0 ≤ n := by
  simp only [innerLeafFails, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  split at h
  · omega
  · split at h
    · omega
    · split at h
      · omega
      · cases h

theorem outerLeafFails_le (s : Typ) (m : Nat) (co : Bool) (n p : Nat) (L : List Typ)
    (h : outerLeafFails s m co n p L = true) : p + 0 ≤ n := by
  simp only [outerLeafFails, beq_iff_eq] at h
  split at h
  · omega
  · split at h
    · omega
    · cases h

theorem outsideQuantifier_le (leaf : Bool → Nat → Nat → List Typ → Bool) (co : Bool) (n p : Nat)
    (L : List Typ) (h : outsideQuantifier leaf co n p L = true) : p + 1 ≤ n := by
  simp only [outsideQuantifier, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- A use of a variable with a closed annotation never fails in b's sense. -/
theorem useFails_closed (u : Use) (s : Typ) (ib ob : List Typ) (dx : Option Nat) (a : Typ)
    (ha : Lib.tcl 0 a = true) : useFails u s ib ob dx a = false := by
  have hI : ∀ T d m, Lib.tcl 0 T = true →
      someLeaf (innerLeafFails s d m) (ib ++ ob) T true 0 [] = false := fun T d m h =>
    someLeaf_closed _ _ 0 (innerLeafFails_le s d m) T true 0 [] h
  have hO : ∀ T m, Lib.tcl 0 T = true →
      someLeaf (outerLeafFails s m) (ib ++ ob) T true 0 [] = false := fun T m h =>
    someLeaf_closed _ _ 0 (outerLeafFails_le s m) T true 0 [] h
  have hIQ : ∀ T d m, Lib.tcl 1 T = true →
      someLeaf (outsideQuantifier (innerLeafFails s d m)) (ib ++ ob) T true 0 [] = false :=
    fun T d m h => someLeaf_closed _ _ 1 (outsideQuantifier_le _) T true 0 [] (by simpa using h)
  have hOQ : ∀ T m, Lib.tcl 1 T = true →
      someLeaf (outsideQuantifier (outerLeafFails s m)) (ib ++ ob) T true 0 [] = false :=
    fun T m h => someLeaf_closed _ _ 1 (outsideQuantifier_le _) T true 0 [] (by simpa using h)
  cases a with
  | TVar k => simp [Lib.tcl] at ha
  | Top => cases u <;> cases dx <;> (delta useFails; simp [useResult, resultFails, someLeaf])
  | Arr a1 r =>
    have hr : Lib.tcl 0 r = true := by simp only [Lib.tcl, Bool.and_eq_true] at ha; exact ha.2
    cases u <;> cases dx <;>
      (delta useFails; simp [useResult, resultFails, hI _ _ _ ha, hO _ _ ha, hI _ _ _ hr, hO _ _ hr])
  | All a1 r =>
    have hr : Lib.tcl 1 r = true := by simp only [Lib.tcl, Bool.and_eq_true] at ha; exact ha.2
    cases u <;> cases dx <;>
      (delta useFails; simp [useResult, resultFails, hI _ _ _ ha, hO _ _ ha, hIQ _ _ _ hr, hOQ _ _ hr])

theorem lookupVar_closed {gamma : List Typ} {ctx : List (Typ × Nat)}
    (hg : ∀ a ∈ gamma, Lib.tcl 0 a = true) (hc : ∀ p ∈ ctx, Lib.tcl 0 p.1 = true) {j : Nat}
    {a : Typ} {dx : Option Nat} (h : lookupVar gamma ctx j = some (a, dx)) : Lib.tcl 0 a = true := by
  simp only [lookupVar] at h
  split at h
  · rename_i a' d hj
    cases h
    exact hc _ (List.mem_of_getElem? hj)
  · cases hj : gamma[j - ctx.length]? with
    | none => rw [hj] at h; cases h
    | some a' =>
      rw [hj] at h; cases h
      exact hg _ (List.mem_of_getElem? hj)

theorem bodyFails_closed (s : Typ) (gamma ob : List Typ) (hg : ∀ a ∈ gamma, Lib.tcl 0 a = true) :
    ∀ (body : Term) ib ctx, (∀ p ∈ ctx, Lib.tcl 0 p.1 = true) → annotsGood body = true →
      bodyFails s gamma ob body ib ctx = false := by
  intro body
  induction body with
  | Var j =>
    intro ib ctx hc _
    simp only [bodyFails]
    cases hl : lookupVar gamma ctx j with
    | none => rfl
    | some p => obtain ⟨a, dx⟩ := p; exact useFails_closed _ _ _ _ _ _ (lookupVar_closed hg hc hl)
  | Abs a u ih =>
    intro ib ctx hc ht
    simp only [annotsGood, Bool.and_eq_true] at ht
    simp only [bodyFails]
    refine ih ib _ ?_ ht.2
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact goodTyp_tcl ht.1
    · exact hc p hp
  | TAbs b u ih =>
    intro ib ctx hc ht
    simp only [annotsGood, Bool.and_eq_true] at ht
    simp only [bodyFails]
    exact ih _ ctx hc ht.2
  | App t1 u =>
    intro ib ctx hc _
    cases t1 with
    | Var j =>
      simp only [bodyFails]
      cases hl : lookupVar gamma ctx j with
      | none => simp
      | some p =>
        obtain ⟨a, dx⟩ := p
        simp [useFails_closed _ _ _ _ _ _ (lookupVar_closed hg hc hl)]
    | _ => simp [bodyFails]
  | TApp t ty =>
    intro ib ctx hc _
    cases t with
    | Var j =>
      simp only [bodyFails]
      cases hl : lookupVar gamma ctx j with
      | none => rfl
      | some p =>
        obtain ⟨a, dx⟩ := p; exact useFails_closed _ _ _ _ _ _ (lookupVar_closed hg hc hl)
    | _ => simp [bodyFails]

theorem spineFails_closed : ∀ (t : Term) (gamma ob : List Typ), (∀ a ∈ gamma, Lib.tcl 0 a = true) →
    annotsGood t = true → spineFails t gamma ob = false := by
  intro t
  induction t with
  | Abs a u ih =>
    intro gamma ob hg ht
    simp only [annotsGood, Bool.and_eq_true] at ht
    simp only [spineFails]
    refine ih _ ob ?_ ht.2
    intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact goodTyp_tcl ht.1
    · exact hg b hb
  | TAbs b u ih =>
    intro gamma ob hg ht
    simp only [annotsGood, Bool.and_eq_true] at ht
    simp only [spineFails]
    exact ih gamma _ hg ht.2
  | TApp t1 s =>
    intro gamma ob hg ht
    cases t1 with
    | TAbs B body =>
      simp only [annotsGood, Bool.and_eq_true] at ht
      simp only [spineFails]
      exact bodyFails_closed s gamma ob hg body [] [] (by simp) ht.1.2
    | _ => simp [spineFails]
  | _ => intros; simp [spineFails]

/-- **b ⊆ ¬annotsGood.** -/
theorem annotsGood_false_of_member (x : Input) (h : member x = true) : annotsGood x.t = false := by
  cases ha : annotsGood x.t with
  | false => rfl
  | true =>
    have := spineFails_closed x.t [] [] (by simp) ha
    simp only [member] at h
    rw [this] at h; cases h

/-! ## The condition against b, and against an exact footprint -/

/-- Closed annotations, without the condition on quantifier bounds. -/
def annotsClosed : Term → Bool
  | Var _ => true
  | Abs a t => Lib.tcl 0 a && annotsClosed t
  | App t1 t2 => annotsClosed t1 && annotsClosed t2
  | TAbs a t => Lib.tcl 0 a && annotsClosed t
  | TApp t a => annotsClosed t && Lib.tcl 0 a

/-- `λf:(∀X∀Y∀Z<:X. Z). (λg:(∀X∀Y∀Z<:X. Y). g) f`. Its annotations are closed, but the bound `X`
of `Z` names an outer quantifier: the buggy `getBound` does not shift it, so `subCheck` reads it
as `Y` and accepts `Z <: Y`, which the base checker rejects. -/
def boundsWitness : Input :=
  ⟨Abs (All Top (All Top (All (TVar 1) (TVar 0))))
    (App (Abs (All Top (All Top (All (TVar 1) (TVar 1)))) (Var 0)) (Var 0))⟩

/-- Closed annotations alone do not give FS (the checker conjunct). -/
theorem annotsClosed_not_enough : Valid boundsWitness ∧ member boundsWitness = false ∧
    annotsClosed boundsWitness.t = true ∧
    Sb.getTyp 40 .Empty boundsWitness.t ≠ Sf.getTyp 40 .Empty boundsWitness.t := by
  unfold Valid
  set_option maxRecDepth 20000 in decide

/-- `ΛX<:Top. λx:X. x`: outside the condition, yet the pair agrees (no shift is ever needed). -/
def agreeWitness : Input := ⟨TAbs Top (Abs (TVar 0) (Var 0))⟩

theorem agree_witness : Valid agreeWitness ∧ member agreeWitness = false ∧
    annotsGood agreeWitness.t = false ∧ Sb.pstep agreeWitness.t = Sf.pstep agreeWitness.t ∧
    Sb.getTyp 40 .Empty agreeWitness.t = Sf.getTyp 40 .Empty agreeWitness.t := by
  unfold Valid
  set_option maxRecDepth 20000 in decide

/-- `ΛX<:Top→Top. λx:X. (ΛY<:Top. x) [Top→X]`, the blind report's in-shape miss: `X` against
`S = Top → X` fails only one level inside the comparison, which b does not claim. -/
def missWitness : Input :=
  ⟨TAbs (Arr Top Top) (Abs (TVar 0) (TApp (TAbs Top (Var 0)) (Arr Top (TVar 0))))⟩

/-- Predicate incompleteness: valid, not a member, P fails (and the pair differs). -/
theorem miss_witness : Valid missWitness ∧ member missWitness = false ∧ ¬ P missWitness ∧
    Sb.getTyp 40 .Empty missWitness.t ≠ Sf.getTyp 40 .Empty missWitness.t := by
  unfold Valid P Etna.Holds
  set_option maxRecDepth 20000 in decide

/-- `ΛX<:Top. λx:X. ΛY<:X. (ΛZ<:Top. x) [Y]`. -/
def reductWitness : Input :=
  ⟨TAbs Top (Abs (TVar 0) (TAbs (TVar 0) (TApp (TAbs Top (Var 0)) (TVar 1))))⟩

/-- **Reduct-side checker difference.** The pair agrees (same step, same input type), yet P fails
and Pf holds: on the common reduct `ΛX<:Top. λx:X. ΛY<:X. x`, the buggy checker reads `x : X` under
`Y` as `x : Y` and rejects it against the input's type, the base checker accepts it. So agreement of
the pair does not give P ↔ Pf; the factoring lemma (`prop_eq_of_annotsGood`) needs the condition
on the reduct as well. This input is also a miss of b. -/
theorem reduct_side_witness : Valid reductWitness ∧ member reductWitness = false ∧
    Sb.pstep reductWitness.t = Sf.pstep reductWitness.t ∧
    Sb.getTyp 40 .Empty reductWitness.t = Sf.getTyp 40 .Empty reductWitness.t ∧
    ¬ P reductWitness ∧ Pf reductWitness ∧
    Sb.pstep reductWitness.t = some (TAbs Top (Abs (TVar 0) (TAbs (TVar 0) (Var 0)))) ∧
    Sb.getTyp 40 .Empty reductWitness.t = some (All Top (Arr (TVar 0) (All (TVar 0) (TVar 1)))) ∧
    Sb.typeCheck .Empty (TAbs Top (Abs (TVar 0) (TAbs (TVar 0) (Var 0))))
      (All Top (Arr (TVar 0) (All (TVar 0) (TVar 1)))) = false ∧
    Sf.typeCheck .Empty (TAbs Top (Abs (TVar 0) (TAbs (TVar 0) (Var 0))))
      (All Top (Arr (TVar 0) (All (TVar 0) (TVar 1)))) = true := by
  unfold Valid P Pf Etna.Holds
  set_option maxRecDepth 20000 in decide

/-- Collateral change: valid, not a member, P and Pf hold, yet both halves of the pair differ
(consistently: the buggy step and checker agree with each other). -/
theorem collateral_witness : Valid fsStepWitness ∧ member fsStepWitness = false ∧
    P fsStepWitness ∧ Pf fsStepWitness ∧ Sb.pstep fsStepWitness.t ≠ Sf.pstep fsStepWitness.t ∧
    Sb.getTyp 40 .Empty fsStepWitness.t ≠ Sf.getTyp 40 .Empty fsStepWitness.t := by
  unfold Valid P Pf Etna.Holds
  set_option maxRecDepth 20000 in decide

end SystemF.Claims.tshift_tvar_no_incr
