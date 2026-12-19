import EtnaLean.SystemF.Claims.subst_abs_no_incr.BS
import EtnaLean.SystemF.SpecLib
/-!
# SystemF/subst_abs_no_incr: fix soundness, and its quantification

* **FS-checker** holds for every input: the mutation touches only `subst`, which the checker never
  calls (`Bridge.getTyp_eq`). It is trivial and says nothing about b.
* **FS-step** is refuted: `fsStepWitness` is valid, not a member, and the two `pstep`s differ.
* **Quantification** (one-sided footprint, a pure input condition): if no β-redex body of the input
  contains an `Abs` (`redexBodiesAbsFree`), the buggy `subst` (which differs from the base one only
  under an `Abs`) is never used differently and the two `pstep`s agree
  (`pstep_eq_of_redexBodiesAbsFree`), hence the composite agrees and `P x ↔ Pf x`
  (`P_iff_Pf_of_redexBodiesAbsFree`, through `P_factor`: P reads the buggy step through the base
  checker, since the checkers are equal; there is no reduct-side checker difference). b lies inside
  the complement (`redexBodiesAbsFree_of_member`); the complement is not an exact footprint
  (`notAbsFree_sameStep`), and it contains non-members that fail P (predicate incompleteness,
  `gap1` / `gap2` / `gap3`) and non-members whose step changes while P still holds (collateral
  change, `fsStepWitness_P`).
-/

namespace SystemF.Claims.subst_abs_no_incr.FS
open SystemF Typ Term Env SystemF.Claims.subst_abs_no_incr
open SystemF.Claims.subst_abs_no_incr.Bridge

/-! ## FS-checker: holds for every input (trivial component) -/

theorem fs_checker (x : Input) :
    Sb_subst_abs_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t := by
  rw [getTyp_eq]

/-! ## FS-step: refuted -/

/-- `λa:⊤. (λb:⊤. λc:⊤. b) a`: the buggy step gives `λa. λc. c`, the base step `λa. λc. a`. -/
def fsStepWitness : Input := ⟨Abs Top (App (Abs Top (Abs Top (Var 1))) (Var 0))⟩

theorem fs_step_refuted :
    Valid fsStepWitness ∧ member fsStepWitness = false ∧
      Sb_subst_abs_no_incr.pstep fsStepWitness.t ≠ Sf.pstep fsStepWitness.t := by
  unfold Valid; decide

/-- FS (the conjunction) is refuted by the same witness. -/
theorem fs_refuted : ¬ ∀ x, Valid x → member x = false →
    Sb_subst_abs_no_incr.pstep x.t = Sf.pstep x.t ∧
      Sb_subst_abs_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t := by
  intro h
  obtain ⟨hv, hm, hne⟩ := fs_step_refuted
  exact hne (h _ hv hm).1

/-- The changed step is a collateral change: P (and Pf) still hold on the witness. -/
theorem fsStepWitness_P : P fsStepWitness ∧ Pf fsStepWitness := by
  unfold P Pf Etna.Holds; decide

/-! ## The footprint's condition -/

/-- The term has no `Abs`. -/
def absFree : Term → Bool
  | Var _ => true
  | Abs _ _ => false
  | App t1 t2 => absFree t1 && absFree t2
  | TAbs _ t => absFree t
  | TApp t _ => absFree t

/-- Every β-redex `App (Abs _ body) _` of `t` has a body without `Abs`. -/
def redexBodiesAbsFree : Term → Bool
  | Var _ => true
  | Abs _ t => redexBodiesAbsFree t
  | App t1 t2 =>
    redexBodiesAbsFree t1 && redexBodiesAbsFree t2 &&
      (match t1 with
       | Abs _ b => absFree b
       | _ => true)
  | TAbs _ t => redexBodiesAbsFree t
  | TApp t _ => redexBodiesAbsFree t

theorem absFree_substTyp : ∀ (t : Term) (k : Nat) (T : Typ),
    absFree (Impl.substTyp t k T) = absFree t := by
  intro t
  induction t <;> intro k T <;> simp_all [Impl.substTyp, absFree]

theorem impl_pstep_app {t1 t2 : Term} (h1 : ∀ a b, t1 = Abs a b → False) :
    Impl.pstep (App t1 t2) =
      match Impl.pstep t1, Impl.pstep t2 with
      | none, none => none
      | mt1, mt2 => some (App (Impl.fromMaybe t1 mt1) (Impl.fromMaybe t2 mt2)) :=
  Impl.pstep.eq_3 t1 t2 h1

theorem impl_pstep_tapp {t : Term} {T : Typ} (h1 : ∀ a b, t = TAbs a b → False) :
    Impl.pstep (TApp t T) = (Impl.pstep t).bind (fun t' => some (TApp t' T)) :=
  Impl.pstep.eq_6 t T h1

/-- A term without `Abs` stays without `Abs` under the base step (it has no β-redex, and
`substTyp` keeps the shape). -/
theorem absFree_fm : ∀ (t : Term), absFree t = true →
    absFree (Impl.fromMaybe t (Impl.pstep t)) = true := by
  intro t
  induction t with
  | Var _ => intro h; exact h
  | Abs _ _ => intro h; simp [absFree] at h
  | App t1 t2 ih1 ih2 =>
    intro h
    simp only [absFree, Bool.and_eq_true] at h
    have h1 : ∀ a b, t1 = Abs a b → False := by intro a b he; subst he; simp [absFree] at h
    have e1 := ih1 h.1
    have e2 := ih2 h.2
    rw [impl_pstep_app h1]
    cases hp1 : Impl.pstep t1 <;> cases hp2 : Impl.pstep t2 <;>
      simp only [hp1, hp2, Impl.fromMaybe] at e1 e2 ⊢ <;> simp [absFree, e1, e2]
  | TAbs U t ih =>
    intro h
    simp only [absFree] at h
    have := ih h
    cases hp : Impl.pstep t <;> simp_all [Impl.pstep, Impl.fromMaybe, absFree]
  | TApp t T ih =>
    intro h
    simp only [absFree] at h
    by_cases hA : ∃ U b, t = TAbs U b
    · obtain ⟨U, b, rfl⟩ := hA
      simp only [absFree] at h
      have := ih h
      cases hp : Impl.pstep b <;>
        simp_all [Impl.pstep, Impl.fromMaybe, absFree, absFree_substTyp]
    · have h1 : ∀ a b, t = TAbs a b → False := fun a b he => hA ⟨a, b, he⟩
      have := ih h
      rw [impl_pstep_tapp h1]
      cases hp : Impl.pstep t <;> simp_all [Impl.fromMaybe, absFree]

/-! ## The buggy and the base substitution agree on terms without `Abs` -/

theorem subst_eq_of_absFree : ∀ (t : Term) (x : Nat) (s : Term), absFree t = true →
    Sb_subst_abs_no_incr.subst t x s = Impl.subst t x s := by
  intro t
  induction t with
  | Var y => intro x s _; rfl
  | Abs _ _ => intro x s h; simp [absFree] at h
  | App t1 t2 ih1 ih2 =>
    intro x s h
    simp only [absFree, Bool.and_eq_true] at h
    simp only [Sb_subst_abs_no_incr.subst, Impl.subst, ih1 x s h.1, ih2 x s h.2]
  | TAbs T t ih =>
    intro x s h
    simp only [absFree] at h
    simp only [Sb_subst_abs_no_incr.subst, Impl.subst, shiftTyp_eq, ih _ _ h]
  | TApp t T ih =>
    intro x s h
    simp only [absFree] at h
    simp only [Sb_subst_abs_no_incr.subst, Impl.subst, ih x s h]

/-! ## Footprint: `Abs`-free redex bodies ⇒ the two steps agree -/

theorem sb_pstep_app {t1 t2 : Term} (h1 : ∀ a b, t1 = Abs a b → False) :
    Sb_subst_abs_no_incr.pstep (App t1 t2) =
      match Sb_subst_abs_no_incr.pstep t1, Sb_subst_abs_no_incr.pstep t2 with
      | none, none => none
      | mt1, mt2 => some (App (Sb_subst_abs_no_incr.fromMaybe t1 mt1)
          (Sb_subst_abs_no_incr.fromMaybe t2 mt2)) :=
  Sb_subst_abs_no_incr.pstep.eq_3 t1 t2 h1

theorem sb_pstep_tapp {t : Term} {T : Typ} (h1 : ∀ a b, t = TAbs a b → False) :
    Sb_subst_abs_no_incr.pstep (TApp t T) =
      (Sb_subst_abs_no_incr.pstep t).bind (fun t' => some (TApp t' T)) :=
  Sb_subst_abs_no_incr.pstep.eq_6 t T h1

theorem pstep_eq_app {t1 t2 : Term} (h1 : ∀ a b, t1 = Abs a b → False)
    (ih1 : Sb_subst_abs_no_incr.pstep t1 = Impl.pstep t1)
    (ih2 : Sb_subst_abs_no_incr.pstep t2 = Impl.pstep t2) :
    Sb_subst_abs_no_incr.pstep (App t1 t2) = Impl.pstep (App t1 t2) := by
  rw [sb_pstep_app h1, impl_pstep_app h1, ih1, ih2, fromMaybe_eq]

theorem pstep_eq_tapp {t : Term} {T : Typ} (h1 : ∀ a b, t = TAbs a b → False)
    (ih : Sb_subst_abs_no_incr.pstep t = Impl.pstep t) :
    Sb_subst_abs_no_incr.pstep (TApp t T) = Impl.pstep (TApp t T) := by
  rw [sb_pstep_tapp h1, impl_pstep_tapp h1, ih]

theorem redexBodiesAbsFree_app {t1 t2 : Term} (h : redexBodiesAbsFree (App t1 t2) = true) :
    redexBodiesAbsFree t1 = true ∧ redexBodiesAbsFree t2 = true := by
  simp only [redexBodiesAbsFree, Bool.and_eq_true] at h
  exact h.1

theorem pstep_eq_of_redexBodiesAbsFree : ∀ (t : Term), redexBodiesAbsFree t = true →
    Sb_subst_abs_no_incr.pstep t = Impl.pstep t
  | Var _, _ => rfl
  | Abs T b, h => by
    simp only [redexBodiesAbsFree] at h
    simp only [Sb_subst_abs_no_incr.pstep, Impl.pstep, pstep_eq_of_redexBodiesAbsFree b h]
  | TAbs T b, h => by
    simp only [redexBodiesAbsFree] at h
    simp only [Sb_subst_abs_no_incr.pstep, Impl.pstep, pstep_eq_of_redexBodiesAbsFree b h]
  | App (Abs T b) t2, h => by
    simp only [redexBodiesAbsFree, Bool.and_eq_true] at h
    obtain ⟨⟨hb, h2⟩, hc⟩ := h
    simp only [Sb_subst_abs_no_incr.pstep, Impl.pstep, pstep_eq_of_redexBodiesAbsFree b hb,
      pstep_eq_of_redexBodiesAbsFree t2 h2, fromMaybe_eq]
    rw [subst_eq_of_absFree _ _ _ (absFree_fm b hc)]
  | App (Var y) t2, h => by
    exact pstep_eq_app (by simp)
      (pstep_eq_of_redexBodiesAbsFree _ (redexBodiesAbsFree_app h).1)
      (pstep_eq_of_redexBodiesAbsFree t2 (redexBodiesAbsFree_app h).2)
  | App (App a b) t2, h => by
    exact pstep_eq_app (by simp)
      (pstep_eq_of_redexBodiesAbsFree (App a b) (redexBodiesAbsFree_app h).1)
      (pstep_eq_of_redexBodiesAbsFree t2 (redexBodiesAbsFree_app h).2)
  | App (TAbs a b) t2, h => by
    exact pstep_eq_app (by simp)
      (pstep_eq_of_redexBodiesAbsFree (TAbs a b) (redexBodiesAbsFree_app h).1)
      (pstep_eq_of_redexBodiesAbsFree t2 (redexBodiesAbsFree_app h).2)
  | App (TApp a b) t2, h => by
    exact pstep_eq_app (by simp)
      (pstep_eq_of_redexBodiesAbsFree (TApp a b) (redexBodiesAbsFree_app h).1)
      (pstep_eq_of_redexBodiesAbsFree t2 (redexBodiesAbsFree_app h).2)
  | TApp (TAbs T b) U, h => by
    simp only [redexBodiesAbsFree] at h
    simp only [Sb_subst_abs_no_incr.pstep, Impl.pstep, pstep_eq_of_redexBodiesAbsFree b h,
      fromMaybe_eq, substTyp_eq]
  | TApp (Var y) U, h => pstep_eq_tapp (by simp) (pstep_eq_of_redexBodiesAbsFree _ h)
  | TApp (Abs a b) U, h => pstep_eq_tapp (by simp) (pstep_eq_of_redexBodiesAbsFree (Abs a b) h)
  | TApp (App a b) U, h => pstep_eq_tapp (by simp) (pstep_eq_of_redexBodiesAbsFree (App a b) h)
  | TApp (TApp a b) U, h => pstep_eq_tapp (by simp) (pstep_eq_of_redexBodiesAbsFree (TApp a b) h)

/-- **FS quantified**: on inputs whose β-redex bodies have no `Abs`, the composite (step, input
type) of the buggy code is the base code's. -/
theorem fs_of_redexBodiesAbsFree (x : Input) (h : redexBodiesAbsFree x.t = true) :
    Sb_subst_abs_no_incr.pstep x.t = Sf.pstep x.t ∧
      Sb_subst_abs_no_incr.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  ⟨pstep_eq_of_redexBodiesAbsFree x.t h, fs_checker x⟩

/-! ## Factoring: P reads the buggy step through the base checker -/

/-- P is the base property's shape applied to the buggy step: the buggy checker (input type and
reduct check) is the base checker, so the only difference P can see is the step. -/
theorem P_factor (x : Input) :
    P x ↔ Etna.Holds (match Sf.getTyp 40 .Empty x.t with
      | none => none
      | some ty => some (SpecLibSf.mtypeCheck (Sb_subst_abs_no_incr.pstep x.t) ty)) := by
  unfold P
  simp only [SpecSb_subst_abs_no_incr.prop_SinglePreserve, getTyp_eq]
  cases Impl.getTyp 40 .Empty x.t with
  | none => rfl
  | some ty =>
    cases Sb_subst_abs_no_incr.pstep x.t with
    | none => rfl
    | some t' =>
      simp only [SpecLibSb_subst_abs_no_incr.mtypeCheck, SpecLib.mtypeCheck, typeCheck_eq]

theorem P_iff_Pf_of_redexBodiesAbsFree (x : Input) (h : redexBodiesAbsFree x.t = true) :
    P x ↔ Pf x := by
  rw [P_factor, pstep_eq_of_redexBodiesAbsFree x.t h]
  rfl

/-! ## The footprint and b: b ⊆ ¬r -/

section
variable {eR : Env} {arg : Term}

/-- A misuse is found only below an abstraction of the redex body (`1 ≤ a`). -/
theorem headMisuse_abs : ∀ (t : Term) {e : Env} {a m : Nat}, headMisuse e eR arg a m t = true →
    1 ≤ a ∨ absFree t = false := by
  intro t
  induction t with
  | Var _ => intro e a m h; simp [headMisuse] at h
  | Abs _ _ => intro e a m _; exact Or.inr rfl
  | TAbs U t ih => intro e a m h; simp only [headMisuse] at h; exact ih h
  | App t1 t2 ih1 ih2 =>
    intro e a m h
    by_cases hA : ∃ U b, t1 = Abs U b
    · obtain ⟨U, b, rfl⟩ := hA; exact Or.inr rfl
    have h1 : ∀ U b, t1 ≠ Abs U b := fun U b he => hA ⟨U, b, he⟩
    by_cases hV : ∃ x, t1 = Var x
    · obtain ⟨x, rfl⟩ := hV
      simp only [headMisuse, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · exact Or.inl h.1.1
      · rcases ih2 h with h | h
        · exact Or.inl h
        · exact Or.inr (by simp only [absFree, h, Bool.and_false])
    · have h2 : ∀ x, t1 ≠ Var x := fun x he => hV ⟨x, he⟩
      rw [BS.headMisuse_app h1 h2, Bool.or_eq_true] at h
      rcases h with h | h
      · rcases ih1 h with h | h
        · exact Or.inl h
        · exact Or.inr (by simp only [absFree, h, Bool.false_and])
      · rcases ih2 h with h | h
        · exact Or.inl h
        · exact Or.inr (by simp only [absFree, h, Bool.and_false])
  | TApp t ty ih =>
    intro e a m h
    by_cases hA : ∃ U b, t = TAbs U b
    · obtain ⟨U, b, rfl⟩ := hA; simp [headMisuse] at h
    have h1 : ∀ U b, t ≠ TAbs U b := fun U b he => hA ⟨U, b, he⟩
    by_cases hV : ∃ x, t = Var x
    · obtain ⟨x, rfl⟩ := hV
      simp only [headMisuse, Bool.and_eq_true, decide_eq_true_eq] at h
      exact Or.inl h.1.1
    · have h2 : ∀ x, t ≠ Var x := fun x he => hV ⟨x, he⟩
      rw [BS.headMisuse_tapp h1 h2] at h
      exact ih h

theorem leafMisbinds_misbound {te : Env} {want got : Option Typ} {mb : Bool}
    (h : leafMisbinds te want mb got = true) : mb = true := by
  unfold leafMisbinds at h
  simp only [Bool.and_eq_true] at h
  exact h.1

/-- A wrong-type chain ends below an abstraction of the redex body (`1 ≤ a`). -/
theorem chainMisbinds_abs : ∀ (t : Term) {e te : Env} {a m : Nat},
    chainMisbinds e te eR arg a m t = true → 1 ≤ a ∨ absFree t = false := by
  intro t
  induction t with
  | Abs _ _ => intro e te a m _; exact Or.inr rfl
  | TAbs U t ih => intro e te a m h; simp only [chainMisbinds] at h; exact ih h
  | Var _ =>
    intro e te a m h
    simp only [chainMisbinds] at h
    have := leafMisbinds_misbound h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact Or.inl this.1
  | App t1 u _ _ =>
    intro e te a m h
    cases t1 with
    | Var _ =>
      simp only [chainMisbinds] at h
      have := leafMisbinds_misbound h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact Or.inl this.1
    | _ => simp [chainMisbinds] at h
  | TApp t1 ty _ =>
    intro e te a m h
    cases t1 with
    | Var _ =>
      simp only [chainMisbinds] at h
      have := leafMisbinds_misbound h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact Or.inl this.1
    | _ => simp [chainMisbinds] at h

end

theorem redexBodiesAbsFree_of_illTypedRedex : ∀ (t : Term) {e : Env},
    illTypedRedex e t = true → redexBodiesAbsFree t = false := by
  intro t
  induction t with
  | Var _ => intro e h; simp [illTypedRedex] at h
  | Abs U t ih => intro e h; simp only [illTypedRedex] at h; simp only [redexBodiesAbsFree, ih h]
  | TAbs U t ih => intro e h; simp only [illTypedRedex] at h; simp only [redexBodiesAbsFree, ih h]
  | App t1 t2 ih1 ih2 =>
    intro e h
    by_cases hA : ∃ U b, t1 = Abs U b
    · obtain ⟨U, b, rfl⟩ := hA
      simp only [illTypedRedex] at h
      rcases headMisuse_abs b h with h | h
      · omega
      · simp only [redexBodiesAbsFree, h, Bool.and_false]
    · have h1 : ∀ U b, t1 ≠ Abs U b := fun U b he => hA ⟨U, b, he⟩
      rw [BS.illTypedRedex_app h1, Bool.or_eq_true] at h
      rcases h with h | h
      · simp only [redexBodiesAbsFree, ih1 h, Bool.false_and]
      · simp only [redexBodiesAbsFree, ih2 h, Bool.and_false, Bool.false_and]
  | TApp t ty ih =>
    intro e h
    by_cases hA : ∃ U b, t = TAbs U b
    · obtain ⟨U, b, rfl⟩ := hA; simp [illTypedRedex] at h
    · have h1 : ∀ U b, t ≠ TAbs U b := fun U b he => hA ⟨U, b, he⟩
      rw [BS.illTypedRedex_tapp h1] at h
      simp only [redexBodiesAbsFree, ih h]

theorem redexBodiesAbsFree_of_spineChainRedex : ∀ (t : Term) {e te : Env},
    spineChainRedex e te t = true → redexBodiesAbsFree t = false := by
  intro t
  induction t with
  | Abs U t ih =>
    intro e te h; simp only [spineChainRedex] at h; simp only [redexBodiesAbsFree, ih h]
  | TAbs U t ih =>
    intro e te h; simp only [spineChainRedex] at h; simp only [redexBodiesAbsFree, ih h]
  | App t1 arg _ _ =>
    intro e te h
    cases t1 with
    | Abs U body =>
      simp only [spineChainRedex] at h
      rcases chainMisbinds_abs body h with h | h
      · omega
      · simp only [redexBodiesAbsFree, h, Bool.and_false]
    | _ => simp [spineChainRedex] at h
  | Var _ => intro e te h; simp [spineChainRedex] at h
  | TApp _ _ _ => intro e te h; simp [spineChainRedex] at h

/-- b ⊆ ¬r: every member has a β-redex whose body contains an `Abs`. -/
theorem redexBodiesAbsFree_of_member (x : Input) (h : member x = true) :
    redexBodiesAbsFree x.t = false := by
  unfold member at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact redexBodiesAbsFree_of_illTypedRedex x.t h
  · exact redexBodiesAbsFree_of_spineChainRedex x.t h

/-- ¬r is not an exact footprint: in `λd:⊤. (λa:⊤. λb:⊤. d) d` the redex body has an `Abs`, but
the variable under it points outside the redex, and the two steps agree. -/
def notAbsFreeWitness : Input := ⟨Abs Top (App (Abs Top (Abs Top (Var 2))) (Var 0))⟩

theorem notAbsFree_sameStep :
    Valid notAbsFreeWitness ∧ member notAbsFreeWitness = false ∧
      redexBodiesAbsFree notAbsFreeWitness.t = false ∧
      Sb_subst_abs_no_incr.pstep notAbsFreeWitness.t = Sf.pstep notAbsFreeWitness.t := by
  unfold Valid; decide

/-! ## ¬r ∖ b: predicate incompleteness (non-members that fail P), OUTCOME.md's gap examples -/

/-- The argument reduces and its new type breaks the leaf:
`(λa:⊤. λb:∀<:⊤.α0. b) ((λz:⊤. z) (λz:⊤. z))`. -/
def gap1 : Input :=
  ⟨App (Abs Top (Abs (All Top (TVar 0)) (Var 0))) (App (Abs Top (Var 0)) (Abs Top (Var 0)))⟩

/-- An inner redex decides the leaf: `λ⊤.Λ⊤.((λ⊤.λα0.((λ⊤.#1) #0)) #0)`. -/
def gap2 : Input :=
  ⟨Abs Top (TAbs Top (App (Abs Top (Abs (TVar 0) (App (Abs Top (Var 1)) (Var 0)))) (Var 0)))⟩

/-- The redex sits inside a type redex: `(Λ⊤.((λ(⊤→⊤).λ⊤.#1) (λ⊤.#0))) [⊤]`. -/
def gap3 : Input :=
  ⟨TApp (TAbs Top (App (Abs (Arr Top Top) (Abs Top (Var 1))) (Abs Top (Var 0)))) Top⟩

theorem gap_incomplete :
    (Valid gap1 ∧ member gap1 = false ∧ redexBodiesAbsFree gap1.t = false ∧ ¬ P gap1) ∧
    (Valid gap2 ∧ member gap2 = false ∧ redexBodiesAbsFree gap2.t = false ∧ ¬ P gap2) ∧
    (Valid gap3 ∧ member gap3 = false ∧ redexBodiesAbsFree gap3.t = false ∧ ¬ P gap3) := by
  unfold Valid P Etna.Holds; decide

end SystemF.Claims.subst_abs_no_incr.FS
