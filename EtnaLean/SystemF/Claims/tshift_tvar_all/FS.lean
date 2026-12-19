import EtnaLean.SystemF.Claims.tshift_tvar_all.FSAgree
import EtnaLean.SystemF.Claims.tshift_tvar_all.BSB
/-!
# SystemF/tshift_tvar_all: fix soundness and its quantification

The mutation is in `tshift`, which both the step (`subst` via `shiftTyp`, `substTyp`, `tsubst`) and
the checker (`getVar`, `getBound`, `tsubst`) call, so neither conjunct is trivial:
- **FS-step: REFUTED** by `fsStepWitness = (Λ<:Top. λx:(∀<:Top. 1). x) [∀<:Top. 0]` (4 term
  nodes): `tsubst` passes the quantifier of `x`'s annotation with `tshift 0 (∀<:Top. 0)`, which
  the buggy code turns into `∀<:Top. 1`. P still holds on it (a collateral change).
- **FS-checker: REFUTED** by `fsCheckerWitness = λx:(∀<:Top. 0). Λ<:Top. x` (3 term nodes, no
  redex): `getVar` shifts `x`'s type over the `Λ` and gets `∀<:Top. 1`.

**Quantification.** `shiftSafe` (`FSAgree.lean`) is a pure input condition:
- `shiftSafe x.t → Sb x = Sf x` on the pair (`pair_eq_of_shiftSafe`), and the property itself
  agrees, reduct check included (`prop_eq_of_shiftSafe`, the factoring lemma);
- b ⊆ ¬shiftSafe (`shiftSafe_of_member`): families A and C write a type `∀<:_. 0`, family B
  has a redex argument with `Λ<:c. λy:0. …`;
- it is not exact (`notExactWitness`: `¬shiftSafe`, the pair agrees), and ¬shiftSafe ∖ b holds
  both predicate incompleteness (`missWitness`, ¬P) and collateral change (`fsStepWitness`, P);
- the checkers also differ on the reduct alone (`reductSideWitness`).
-/

namespace SystemF.Claims.tshift_tvar_all
open SystemF Typ Term Env

/-! ## Witnesses -/

/-- `(Λ<:Top. λx:(∀<:Top. 1). x) [∀<:Top. 0]`. -/
def fsStepWitness : Input :=
  ⟨TApp (TAbs Top (Abs (All Top (TVar 1)) (Var 0))) (All Top (TVar 0))⟩

theorem fsStepWitness_facts : Valid fsStepWitness ∧ member fsStepWitness = false ∧
    Sb.pstep fsStepWitness.t ≠ Sf.pstep fsStepWitness.t := by
  refine ⟨?_, ?_, ?_⟩ <;> (try unfold Valid) <;> decide

/-- On `fsStepWitness` the buggy code still satisfies P: a collateral change. -/
theorem fsStepWitness_P : SpecSb_tshift_tvar_all.prop_SinglePreserve fsStepWitness.t = some true := by
  decide

/-- `λx:(∀<:Top. 0). Λ<:Top. x`. -/
def fsCheckerWitness : Input := ⟨Abs (All Top (TVar 0)) (TAbs Top (Var 0))⟩

theorem fsCheckerWitness_facts : Valid fsCheckerWitness ∧ member fsCheckerWitness = false ∧
    Sb.getTyp 40 .Empty fsCheckerWitness.t ≠ Sf.getTyp 40 .Empty fsCheckerWitness.t := by
  refine ⟨?_, ?_, ?_⟩ <;> (try unfold Valid) <;> decide

/-- `λx:(∀<:Top. 0). x`: not `shiftSafe`, but nothing is shifted, so the pair agrees. -/
def notExactWitness : Input := ⟨Abs (All Top (TVar 0)) (Var 0)⟩

theorem notExactWitness_facts : Valid notExactWitness ∧ member notExactWitness = false ∧
    shiftSafe notExactWitness.t = false ∧ Sb.pstep notExactWitness.t = Sf.pstep notExactWitness.t ∧
    Sb.getTyp 40 .Empty notExactWitness.t = Sf.getTyp 40 .Empty notExactWitness.t := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (try unfold Valid) <;> decide

/-- The blind report's single-redex miss `λx:∀<:Top.0. (Λ<:Top. x [0→0]) [Top→Top]` (gap 2):
valid, not a member, ¬P. The steps agree; the checker types the input differently. -/
def missWitness : Input :=
  ⟨Abs (All Top (TVar 0)) (TApp (TAbs Top (TApp (Var 0) (Arr (TVar 0) (TVar 0)))) (Arr Top Top))⟩

theorem missWitness_facts : Valid missWitness ∧ member missWitness = false ∧ ¬ P missWitness ∧
    Sb.pstep missWitness.t = Sf.pstep missWitness.t ∧
    Sb.getTyp 40 .Empty missWitness.t ≠ Sf.getTyp 40 .Empty missWitness.t := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Valid; decide
  · decide
  · intro h; exact h (by decide)
  · decide
  · decide

/-- `λx:(∀<:Top. 0). (λg:Top. Λ<:Top. g) x`: the pair agrees (nothing is shifted in the input),
but on the common reduct `λx. Λ<:Top. x` the two checkers compute different types. -/
def reductSideWitness : Input :=
  ⟨Abs (All Top (TVar 0)) (App (Abs Top (TAbs Top (Var 0))) (Var 0))⟩

/-- The common reduct of `reductSideWitness`. -/
def reductSideReduct : Term := Abs (All Top (TVar 0)) (TAbs Top (Var 0))

theorem reductSideWitness_facts : Valid reductSideWitness ∧ member reductSideWitness = false ∧
    Sb.pstep reductSideWitness.t = some reductSideReduct ∧
    Sf.pstep reductSideWitness.t = some reductSideReduct ∧
    Sb.getTyp 40 .Empty reductSideWitness.t = Sf.getTyp 40 .Empty reductSideWitness.t ∧
    Sb.getTyp 1000 .Empty reductSideReduct ≠ Sf.getTyp 1000 .Empty reductSideReduct := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try unfold Valid) <;> decide

/-- On `reductSideWitness` both verdicts are `some true`: the reduct-side difference is masked. -/
theorem reductSideWitness_verdicts :
    SpecSb_tshift_tvar_all.prop_SinglePreserve reductSideWitness.t = some true ∧
    SpecSf.prop_SinglePreserve reductSideWitness.t = some true := by
  constructor <;> decide

/-! ## b ⊆ ¬shiftSafe -/

theorem typesTfa_of_famA : ∀ (t : Term) (bs : List Typ), famA bs t = true → typesTfa t = false := by
  intro t
  induction t with
  | Abs ty t ih =>
    intro bs h
    simp only [famA, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · simp [typesTfa, tfa]
      · simp at h
    · simp [typesTfa, ih bs h]
  | TAbs d t ih => intro bs h; simp only [famA] at h; simp [typesTfa, ih _ h]
  | _ => intro bs h; simp [famA] at h

theorem typesTfa_of_famC : ∀ (t : Term), famC t = true → typesTfa t = false := by
  intro t
  induction t with
  | Abs ty t ih => intro h; simp only [famC] at h; simp [typesTfa, ih h]
  | TAbs d t ih => intro h; simp only [famC] at h; simp [typesTfa, ih h]
  | TApp t S _ =>
    intro h
    unfold famC at h
    split at h
    · rename_i heq; cases heq
    · rename_i heq; cases heq
    · rename_i heq; cases heq; simp [typesTfa, tfa]
    · simp at h
  | _ => intro h; simp [famC] at h

theorem termTfa_of_argHasBoundUse {k : Nat} {fo : List Typ} :
    ∀ (t : Term) (ap : List Typ), argHasBoundUse k fo ap t = true → ∀ c, termTfa c t = false := by
  intro t
  induction t with
  | Var _ => intro ap h; simp [argHasBoundUse] at h
  | Abs ty t ih => intro ap h c; simp only [argHasBoundUse] at h; simp [termTfa, ih ap h c]
  | App t1 t2 ih1 ih2 =>
    intro ap h c
    have h' : argHasBoundUse k fo ap t1 = true ∨ argHasBoundUse k fo ap t2 = true := by
      cases t1 <;> simp_all [argHasBoundUse]
    rcases h' with h' | h' <;> simp [termTfa, ih1 ap, ih2 ap, h']
  | TApp t T ih =>
    intro ap h c
    have h' : argHasBoundUse k fo ap t = true := by cases t <;> simp_all [argHasBoundUse]
    simp [termTfa, ih ap h' c]
  | TAbs c' t ih =>
    intro ap h c
    simp only [argHasBoundUse, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · simp [termTfa, tfa]
      · simp [termTfa, tfa]
      · simp at h
    · simp [termTfa, ih _ h]

theorem redexArgsTfa_of_famB : ∀ (t : Term) (bs : List Typ), famB bs t = true →
    redexArgsTfa t = false := by
  intro t
  induction t with
  | Var _ => intro bs h; simp [famB] at h
  | Abs ty t ih => intro bs h; simp only [famB] at h; simp [redexArgsTfa, ih bs h]
  | TAbs d t ih => intro bs h; simp only [famB] at h; simp [redexArgsTfa, ih _ h]
  | App t1 t2 ih1 ih2 =>
    intro bs h
    by_cases habs : ∃ a b, t1 = Abs a b
    · obtain ⟨T, f, rfl⟩ := habs
      simp only [famB] at h
      obtain ⟨K, fo, -, hu, -⟩ := bodyThenArg_bad t2 f 0 0 bs h
      simp [redexArgsTfa, termTfa_of_argHasBoundUse t2 [] hu 0]
    · have h' : famB bs t1 = true ∨ famB bs t2 = true := by
        cases t1 <;> simp_all [famB]
      rcases h' with h' | h' <;> simp [redexArgsTfa, ih1 bs, ih2 bs, h']
  | TApp t T ih =>
    intro bs h
    have h' : famB bs t = true := by cases t <;> simp_all [famB]
    simp [redexArgsTfa, ih bs h']

/-- **b ⊆ ¬shiftSafe.** -/
theorem shiftSafe_of_member (x : Input) (hm : member x = true) : shiftSafe x.t = false := by
  simp only [member, Bool.or_eq_true] at hm
  rcases hm with (hA | hB) | hC
  · simp [shiftSafe, typesTfa_of_famA x.t [] hA]
  · simp [shiftSafe, redexArgsTfa_of_famB x.t [] hB]
  · simp [shiftSafe, typesTfa_of_famC x.t hC]

/-- Under `shiftSafe`, P (buggy) and Pf (base) coincide. -/
theorem P_iff_Pf_of_shiftSafe (x : Input) (h : shiftSafe x.t = true) : P x ↔ Pf x := by
  simp only [P, Pf, prop_eq_of_shiftSafe x.t h]

end SystemF.Claims.tshift_tvar_all
