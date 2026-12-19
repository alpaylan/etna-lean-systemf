import EtnaLean.SystemF.Claims.shift_var_no_incr.Bridge
import EtnaLean.SystemF.Claims.shift_var_no_incr.BS
import EtnaLean.SystemF.Variants.SpecSf
import EtnaLean.SystemF.Lib.Preserve
/-!
# SystemF/shift_var_no_incr: fix soundness and its quantification

S is the pair (`pstep x.t`, `getTyp 40 .Empty x.t`).

* **FS-checker: PROVED, trivially** (`fs_checker`): the checker never calls `shift`, so
  `Sb.getTyp = Sf.getTyp` for every input (`Bridge.getTyp_eq`). No evidence about b.
* **FS-step: REFUTED** (`fs_step_refuted`): `fsWitness = λy:Top. (λp:Top. λq:Top. p) y` is valid,
  not in b, and the buggy step gives `λy. λq. q` where the base step gives `λy. λq. y`.
  (Its P holds: both reducts have type `Top → Top → Top`; a collateral change.)
* **FS (conjunction): REFUTED** by the same witness (`fs_refuted`).

Quantification:

* **Factoring** (`P_iff`): P reads the code under test only through `Sb.pstep` (the input's type and
  the reduct's check use a checker equal to the base one), so there are no reduct-side checker
  differences, and `P x ↔ Pf x` whenever the steps agree (`P_iff_Pf_of_pstep_eq`).
* **Sufficient input condition** (`S_eq_of_redexArgsClosed`): if every β-redex argument
  `App (Abs _ _) u` in `x.t` has no free term variable (`redexArgsClosed`), then `Sb x = Sf x`.
  It is one-sided, not exact: `notClosed_but_equal` has a non-closed argument and the same step.
* **b is inside the difference set** (`member_pstep_ne`): for valid members of b the steps differ,
  hence `member_not_redexArgsClosed`. So `b ⊆ {Sb ≠ Sf} ⊆ ¬redexArgsClosed` on valid inputs.
* `{Sb ≠ Sf} ∖ b` contains collateral changes (`fsWitness`: P holds) and predicate incompleteness
  (`incompleteWitness`, the first gap example of the blind report: P fails).
-/

namespace SystemF.Claims.shift_var_no_incr
open SystemF Typ Term Env

/-! ## FS-checker (trivial) -/

/-- **FS-checker: PROVED** for every input (the mutation does not touch the checker). -/
theorem fs_checker : ∀ x : Input, Valid x → member x = false →
    Sb_shift_var_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t := by
  intro x _ _
  rw [getTyp_eq]

/-! ## FS-step and FS: refuted -/

/-- `λy:Top. (λp:Top. λq:Top. p) y` (6 nodes). -/
def fsWitness : Input := ⟨Abs Top (App (Abs Top (Abs Top (Var 1))) (Var 0))⟩

theorem fsWitness_facts :
    Valid fsWitness ∧ member fsWitness = false ∧
      Sb_shift_var_no_incr.pstep fsWitness.t = some (Abs Top (Abs Top (Var 0))) ∧
      Sf.pstep fsWitness.t = some (Abs Top (Abs Top (Var 1))) ∧
      SpecSb_shift_var_no_incr.prop_SinglePreserve fsWitness.t = some true := by
  unfold Valid
  decide

/-- **FS-step: REFUTED**. -/
theorem fs_step_refuted : Valid fsWitness ∧ member fsWitness = false ∧
    Sb_shift_var_no_incr.pstep fsWitness.t ≠ Sf.pstep fsWitness.t := by
  obtain ⟨hv, hm, hb, hf, _⟩ := fsWitness_facts
  exact ⟨hv, hm, by rw [hb, hf]; decide⟩

/-- **FS (conjunction): REFUTED**. -/
theorem fs_refuted : ¬ ∀ x : Input, Valid x → member x = false →
    Sb_shift_var_no_incr.pstep x.t = Sf.pstep x.t ∧
      Sb_shift_var_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t := by
  intro h
  obtain ⟨hv, hm, hne⟩ := fs_step_refuted
  exact hne (h fsWitness hv hm).1

/-! ## Factoring: P reads the buggy code only through `pstep` -/

theorem P_iff (x : Input) :
    P x ↔ Etna.Holds (match Sf.getTyp 40 .Empty x.t with
      | none => none
      | some ty => some (SpecLib.mtypeCheck (Sb_shift_var_no_incr.pstep x.t) ty)) := by
  unfold P
  simp only [SpecSb_shift_var_no_incr.prop_SinglePreserve, getTyp_eq, mtypeCheck_eq]
  cases Impl.getTyp 40 .Empty x.t <;> rfl

theorem P_iff_Pf_of_pstep_eq (x : Input)
    (h : Sb_shift_var_no_incr.pstep x.t = Sf.pstep x.t) : P x ↔ Pf x := by
  rw [P_iff, h]
  unfold Pf
  simp only [SpecSf.prop_SinglePreserve]
  cases Sf.getTyp 40 .Empty x.t <;> rfl

/-! ## A sufficient input condition for `Sb x = Sf x` -/

/-- All free term variables of `t` are below `n`. -/
def closedAbove : Nat → Term → Bool
  | n, Var y => decide (y < n)
  | n, Abs _ t => closedAbove (n + 1) t
  | n, App t u => closedAbove n t && closedAbove n u
  | n, TAbs _ t => closedAbove n t
  | n, TApp t _ => closedAbove n t

def isAbs : Term → Bool
  | Abs _ _ => true
  | _ => false

/-- Every β-redex `App (Abs _ _) u` in `t` has an argument `u` without free term variables. -/
def redexArgsClosed : Term → Bool
  | Var _ => true
  | Abs _ t => redexArgsClosed t
  | App t u => (!isAbs t || closedAbove 0 u) && redexArgsClosed t && redexArgsClosed u
  | TAbs _ t => redexArgsClosed t
  | TApp t _ => redexArgsClosed t

theorem redexArgsClosed_app (t u : Term) : redexArgsClosed (App t u) =
    ((!isAbs t || closedAbove 0 u) && redexArgsClosed t && redexArgsClosed u) := rfl

theorem redexArgsClosed_tapp (t : Term) (T : Typ) :
    redexArgsClosed (TApp t T) = redexArgsClosed t := rfl

theorem closedAbove_app (n : Nat) (t u : Term) :
    closedAbove n (App t u) = (closedAbove n t && closedAbove n u) := rfl

theorem closedAbove_tapp (n : Nat) (t : Term) (T : Typ) :
    closedAbove n (TApp t T) = closedAbove n t := rfl

theorem closedAbove_mono : ∀ (t : Term) (n m : Nat), closedAbove n t = true → n ≤ m →
    closedAbove m t = true
  | Var y, n, m, h, hnm => by simp [closedAbove] at h ⊢; omega
  | Abs _ t, n, m, h, hnm => closedAbove_mono t (n + 1) (m + 1) h (by omega)
  | App t u, n, m, h, hnm => by
    simp only [closedAbove, Bool.and_eq_true] at h ⊢
    exact ⟨closedAbove_mono t n m h.1 hnm, closedAbove_mono u n m h.2 hnm⟩
  | TAbs _ t, n, m, h, hnm => closedAbove_mono t n m h hnm
  | TApp t _, n, m, h, hnm => closedAbove_mono t n m h hnm

theorem impl_shift_closed : ∀ (t : Term) (c : Nat), closedAbove c t = true →
    Impl.shift (c : Int) t = t
  | Var y, c, h => by simp [closedAbove] at h; simp [Impl.shift]; omega
  | Abs _ t, c, h => by
    simp only [closedAbove] at h
    simp only [Impl.shift, Int.toNat_natCast]
    rw [Nat.add_comm 1 c, impl_shift_closed t (c + 1) h]
  | App t u, c, h => by
    simp only [closedAbove, Bool.and_eq_true] at h
    simp [Impl.shift, impl_shift_closed t c h.1, impl_shift_closed u c h.2]
  | TAbs _ t, c, h => by simp [Impl.shift, impl_shift_closed t c h]
  | TApp t _, c, h => by simp [Impl.shift, impl_shift_closed t c h]

theorem impl_shift_zero_closed {a : Term} (h : closedAbove 0 a = true) : Impl.shift 0 a = a :=
  impl_shift_closed a 0 h

theorem closedAbove_shiftTyp : ∀ (t : Term) (n c : Nat),
    closedAbove n (Impl.shiftTyp c t) = closedAbove n t
  | Var _, _, _ => rfl
  | Abs _ t, n, c => closedAbove_shiftTyp t (n + 1) c
  | App t u, n, c => by
    simp [Impl.shiftTyp, closedAbove, closedAbove_shiftTyp t, closedAbove_shiftTyp u]
  | TAbs _ t, n, c => closedAbove_shiftTyp t n (1 + c)
  | TApp t _, n, c => closedAbove_shiftTyp t n c

theorem closedAbove_substTyp : ∀ (t : Term) (n x : Nat) (T : Typ),
    closedAbove n (Impl.substTyp t x T) = closedAbove n t
  | Var _, _, _, _ => rfl
  | Abs _ t, n, x, T => closedAbove_substTyp t (n + 1) x T
  | App t u, n, x, T => by
    simp [Impl.substTyp, closedAbove, closedAbove_substTyp t, closedAbove_substTyp u]
  | TAbs _ t, n, x, T => closedAbove_substTyp t n (1 + x) (Impl.tshift 0 T)
  | TApp t _, n, x, T => closedAbove_substTyp t n x T

/-- The base `subst` of a closed argument keeps a term closed. -/
theorem closedAbove_subst {a : Term} (ha : closedAbove 0 a = true) : ∀ (b : Term) (n x : Nat),
    closedAbove (n + 1) b = true → x ≤ n → closedAbove n (Impl.subst b x a) = true
  | Var y, n, x, h, hx => by
    simp only [closedAbove, decide_eq_true_eq] at h
    simp only [Impl.subst]
    split
    · simp [closedAbove]; omega
    · split
      · exact closedAbove_mono a 0 n ha (by omega)
      · simp [closedAbove]; omega
  | Abs _ t, n, x, h, hx => by
    simp only [closedAbove] at h
    simp only [Impl.subst, closedAbove, impl_shift_zero_closed ha]
    exact closedAbove_subst ha t (n + 1) (1 + x) h (by omega)
  | App t u, n, x, h, hx => by
    simp only [closedAbove, Bool.and_eq_true] at h
    simp only [Impl.subst, closedAbove, Bool.and_eq_true]
    exact ⟨closedAbove_subst ha t n x h.1 hx, closedAbove_subst ha u n x h.2 hx⟩
  | TAbs _ t, n, x, h, hx => by
    simp only [closedAbove] at h
    simp only [Impl.subst, closedAbove]
    exact closedAbove_subst (by rw [closedAbove_shiftTyp]; exact ha) t n x h hx
  | TApp t _, n, x, h, hx => by
    simp only [closedAbove] at h
    simp only [Impl.subst, closedAbove]
    exact closedAbove_subst ha t n x h hx

/-- On a closed argument the buggy and the base `subst` agree. -/
theorem subst_eq_of_closed : ∀ (b : Term) (x : Nat) (a : Term), closedAbove 0 a = true →
    Sb_shift_var_no_incr.subst b x a = Impl.subst b x a
  | Var _, _, _, _ => rfl
  | Abs _ t, x, a, ha => by
    simp only [Sb_shift_var_no_incr.subst, Impl.subst, shift_id, impl_shift_zero_closed ha,
      subst_eq_of_closed t (1 + x) a ha]
  | App t u, x, a, ha => by
    simp only [Sb_shift_var_no_incr.subst, Impl.subst, subst_eq_of_closed t x a ha,
      subst_eq_of_closed u x a ha]
  | TAbs _ t, x, a, ha => by
    simp only [Sb_shift_var_no_incr.subst, Impl.subst, shiftTyp_eq]
    rw [subst_eq_of_closed t x _ (by rw [closedAbove_shiftTyp]; exact ha)]
  | TApp t _, x, a, ha => by
    simp only [Sb_shift_var_no_incr.subst, Impl.subst, subst_eq_of_closed t x a ha]

theorem closedAbove_fromMaybe {n : Nat} {t : Term} {o : Option Term} (ht : closedAbove n t = true)
    (h : ∀ t', o = some t' → closedAbove n t' = true) :
    closedAbove n (Impl.fromMaybe t o) = true := by
  cases o with
  | none => exact ht
  | some t' => exact h t' rfl

/-- Under `redexArgsClosed`, the base `pstep` keeps a term closed. -/
theorem impl_pstep_closed : ∀ (t : Term) (n : Nat) (t' : Term), redexArgsClosed t = true →
    closedAbove n t = true → Impl.pstep t = some t' → closedAbove n t' = true
  | Var _, _, _, _, _, h => by simp [Impl.pstep] at h
  | Abs C t, n, t', hr, hc, h => by
    obtain ⟨b, hb, rfl⟩ := Lib.pstep_abs_some h
    exact impl_pstep_closed t (n + 1) b hr hc hb
  | App (Abs C t1) t2, n, t', hr, hc, h => by
    rw [redexArgsClosed_app, Bool.and_eq_true, Bool.and_eq_true] at hr
    obtain ⟨⟨hclosed, hr1⟩, hr2⟩ := hr
    simp only [isAbs, Bool.not_true, Bool.false_or] at hclosed
    simp only [closedAbove, Bool.and_eq_true] at hc
    simp only [Impl.pstep, Option.some.injEq] at h
    subst h
    exact closedAbove_subst
      (closedAbove_fromMaybe hclosed fun b hb => impl_pstep_closed t2 0 b hr2 hclosed hb) _ n 0
      (closedAbove_fromMaybe hc.1 fun b hb => impl_pstep_closed t1 (n + 1) b hr1 hc.1 hb)
      (Nat.zero_le n)
  | App (Var m) u, n, t', hr, hc, h | App (App t1 t2) u, n, t', hr, hc, h
  | App (TAbs t1 t2) u, n, t', hr, hc, h | App (TApp t1 t2) u, n, t', hr, hc, h => by
    rw [redexArgsClosed_app, Bool.and_eq_true, Bool.and_eq_true] at hr
    rw [Lib.pstep_app_some (by simp) h]
    rw [closedAbove_app, Bool.and_eq_true] at hc
    rw [closedAbove_app, Bool.and_eq_true]
    exact ⟨closedAbove_fromMaybe hc.1 fun b hb => impl_pstep_closed _ n b hr.1.2 hc.1 hb,
      closedAbove_fromMaybe hc.2 fun b hb => impl_pstep_closed u n b hr.2 hc.2 hb⟩
  | TAbs C t, n, t', hr, hc, h => by
    obtain ⟨b, hb, rfl⟩ := Lib.pstep_tabs_some h
    exact impl_pstep_closed t n b hr hc hb
  | TApp (TAbs C t) T, n, t', hr, hc, h => by
    simp only [Impl.pstep, Option.some.injEq] at h
    subst h
    rw [closedAbove_substTyp]
    exact closedAbove_fromMaybe hc fun b hb => impl_pstep_closed t n b hr hc hb
  | TApp (Var m) T, n, t', hr, hc, h | TApp (Abs t1 t2) T, n, t', hr, hc, h
  | TApp (App t1 t2) T, n, t', hr, hc, h | TApp (TApp t1 t2) T, n, t', hr, hc, h => by
    obtain ⟨b, hb, rfl⟩ := Lib.pstep_tapp_some (by simp) h
    rw [redexArgsClosed_tapp] at hr
    rw [closedAbove_tapp] at hc ⊢
    exact impl_pstep_closed _ n b hr hc hb

theorem fromMaybe_closed_of_pstep {t : Term} (hr : redexArgsClosed t = true)
    (hc : closedAbove 0 t = true) : closedAbove 0 (Impl.fromMaybe t (Impl.pstep t)) = true :=
  closedAbove_fromMaybe hc fun b hb => impl_pstep_closed t 0 b hr hc hb

/-- Under `redexArgsClosed`, the buggy and the base step agree. -/
theorem pstep_eq_of_redexArgsClosed : ∀ t : Term, redexArgsClosed t = true →
    Sb_shift_var_no_incr.pstep t = Impl.pstep t
  | Var _, _ => rfl
  | Abs C t, hr => by
    simp only [Sb_shift_var_no_incr.pstep, Impl.pstep, pstep_eq_of_redexArgsClosed t hr]
  | App (Abs C t1) t2, hr => by
    rw [redexArgsClosed_app, Bool.and_eq_true, Bool.and_eq_true] at hr
    obtain ⟨⟨hclosed, hr1⟩, hr2⟩ := hr
    simp only [isAbs, Bool.not_true, Bool.false_or] at hclosed
    simp only [Sb_shift_var_no_incr.pstep, Impl.pstep, fromMaybe_eq,
      pstep_eq_of_redexArgsClosed t1 hr1, pstep_eq_of_redexArgsClosed t2 hr2]
    rw [subst_eq_of_closed _ 0 _ (fromMaybe_closed_of_pstep hr2 hclosed)]
  | App (Var m) u, hr | App (App t1 t2) u, hr | App (TAbs t1 t2) u, hr | App (TApp t1 t2) u, hr => by
    rw [redexArgsClosed_app, Bool.and_eq_true, Bool.and_eq_true] at hr
    rw [Sb_shift_var_no_incr.pstep.eq_3 _ _ (by simp), Impl.pstep.eq_3 _ _ (by simp),
      pstep_eq_of_redexArgsClosed _ hr.1.2, pstep_eq_of_redexArgsClosed u hr.2]
    rfl
  | TAbs C t, hr => by
    simp only [Sb_shift_var_no_incr.pstep, Impl.pstep, pstep_eq_of_redexArgsClosed t hr]
  | TApp (TAbs C t) T, hr => by
    simp only [Sb_shift_var_no_incr.pstep, Impl.pstep, fromMaybe_eq, substTyp_eq,
      pstep_eq_of_redexArgsClosed t hr]
  | TApp (Var m) T, hr | TApp (Abs t1 t2) T, hr | TApp (App t1 t2) T, hr | TApp (TApp t1 t2) T, hr => by
    rw [redexArgsClosed_tapp] at hr
    rw [Sb_shift_var_no_incr.pstep.eq_6 _ _ (by simp), Impl.pstep.eq_6 _ _ (by simp),
      pstep_eq_of_redexArgsClosed _ hr]

/-- **Sufficient condition** for `Sb x = Sf x` on the pair (step, checker verdict). -/
theorem S_eq_of_redexArgsClosed (x : Input) (h : redexArgsClosed x.t = true) :
    Sb_shift_var_no_incr.pstep x.t = Sf.pstep x.t ∧
      Sb_shift_var_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  ⟨pstep_eq_of_redexArgsClosed x.t h, by rw [getTyp_eq]⟩

/-- The condition is not necessary: `λy:Top. (λp:Top. p) y` has a non-closed redex argument and
the same step on both codes. -/
def notClosedWitness : Input := ⟨Abs Top (App (Abs Top (Var 0)) (Var 0))⟩

theorem notClosed_but_equal : Valid notClosedWitness ∧
    redexArgsClosed notClosedWitness.t = false ∧
    Sb_shift_var_no_incr.pstep notClosedWitness.t = Sf.pstep notClosedWitness.t := by
  unfold Valid
  decide

/-! ## b is inside the difference set -/

theorem typeCheckAt_eq_typeCheckN (n : Nat) (e : Env) (t : Term) (ty : Typ) :
    typeCheckAt n e t ty = Lib.typeCheckN n e t ty := by
  simp only [typeCheckAt, Lib.typeCheckN, getTyp_eq, subCheck_eq]
  cases Impl.getTyp n e t <;> rfl

/-- On valid members of b the buggy and the base step differ: the buggy reduct is rejected at
every fuel (`member_reduct_rejected`), while the base reduct is accepted at all large fuels
(`Lib.pstep_preserves_mod_fuel`), and the two checkers are equal. -/
theorem member_pstep_ne (x : Input) (hv : Valid x) (hm : member x = true) :
    Sb_shift_var_no_incr.pstep x.t ≠ Sf.pstep x.t := by
  intro heq
  obtain ⟨X, t', hX, hs, hrej⟩ := member_reduct_rejected x hv hm
  rw [getTyp_eq] at hX
  rw [heq] at hs
  obtain ⟨N, hN⟩ := Lib.pstep_preserves_mod_fuel 40 x.t t' X hX hs
  have h := hrej N
  rw [typeCheckAt_eq_typeCheckN, hN N (Nat.le_refl N)] at h
  cases h

theorem member_not_redexArgsClosed (x : Input) (hv : Valid x) (hm : member x = true) :
    redexArgsClosed x.t = false := by
  cases h : redexArgsClosed x.t with
  | false => rfl
  | true => exact absurd (pstep_eq_of_redexArgsClosed x.t h) (member_pstep_ne x hv hm)

/-! ## The difference set outside b -/

/-- Predicate incompleteness: the first gap example of the blind report,
`ΛX<:Top. λf:Top→X. (λg:X→X. λy:X. g) f`, is valid, not in b, steps differently, and fails P. -/
def incompleteWitness : Input :=
  ⟨TAbs Top (Abs (Arr Top (TVar 0))
    (App (Abs (Arr (TVar 0) (TVar 0)) (Abs (TVar 0) (Var 1))) (Var 0)))⟩

theorem incompleteWitness_facts : Valid incompleteWitness ∧ member incompleteWitness = false ∧
    Sb_shift_var_no_incr.pstep incompleteWitness.t ≠ Sf.pstep incompleteWitness.t ∧
    SpecSb_shift_var_no_incr.prop_SinglePreserve incompleteWitness.t = some false := by
  unfold Valid
  decide

theorem incompleteWitness_not_P : ¬ P incompleteWitness :=
  fun h => h incompleteWitness_facts.2.2.2

/-- Collateral change: `fsWitness` is valid, not in b, steps differently, and satisfies P. -/
theorem collateral_change : Valid fsWitness ∧ member fsWitness = false ∧
    Sb_shift_var_no_incr.pstep fsWitness.t ≠ Sf.pstep fsWitness.t ∧ P fsWitness := by
  obtain ⟨hv, hm, hne⟩ := fs_step_refuted
  refine ⟨hv, hm, hne, ?_⟩
  unfold P Etna.Holds
  rw [fsWitness_facts.2.2.2.2]
  decide

end SystemF.Claims.shift_var_no_incr
