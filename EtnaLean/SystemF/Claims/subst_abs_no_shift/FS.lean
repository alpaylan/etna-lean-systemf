import EtnaLean.SystemF.Claims.subst_abs_no_shift.Pred
import EtnaLean.SystemF.Claims.subst_abs_no_shift.Bridge
/-!
# SystemF/subst_abs_no_shift: fix soundness, and its quantification

* **FS-checker** holds for every input: the mutation touches only `subst`, which the checker never
  calls (`Bridge.getTyp_eq`). It is trivial and says nothing about b.
* **FS-step** is refuted: `fsStepWitness` is valid, not a member, and the two `pstep`s differ.
* **Quantification** (one-sided footprint, a pure input condition): if every β-redex argument of
  the input is closed for term variables (`redexArgsClosed`), the two `pstep`s agree
  (`pstep_eq_of_redexArgsClosed`), hence the composite agrees and `P x ↔ Pf x`
  (`P_iff_Pf_of_redexArgsClosed`, through `P_factor`: P reads the buggy step through the base
  checker, since the checkers are equal; there is no reduct-side checker difference). b lies inside
  the complement (`redexArgsClosed_of_member`); the complement is not an exact footprint
  (`notClosed_sameStep`), and it contains non-members that fail P (predicate incompleteness,
  `gap1` / `gap2` / `gap3`) and non-members whose step changes while P still holds (collateral
  change, `fsStepWitness_P`).
-/

namespace SystemF.Claims.subst_abs_no_shift.FS
open SystemF Typ Term Env SystemF.Claims.subst_abs_no_shift
open SystemF.Claims.subst_abs_no_shift.Bridge

/-! ## FS-checker: holds for every input (trivial component) -/

theorem fs_checker (x : Input) :
    Sb_subst_abs_no_shift.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t := by
  rw [getTyp_eq]

/-! ## FS-step: refuted -/

/-- `λa:⊤. (λb:⊤. λc:⊤. b) a`: the buggy step gives `λa. λc. c`, the base step `λa. λc. a`. -/
def fsStepWitness : Input := ⟨Abs Top (App (Abs Top (Abs Top (Var 1))) (Var 0))⟩

theorem fs_step_refuted :
    Valid fsStepWitness ∧ member fsStepWitness = false ∧
      Sb_subst_abs_no_shift.pstep fsStepWitness.t ≠ Sf.pstep fsStepWitness.t := by
  unfold Valid; decide

/-- FS (the conjunction) is refuted by the same witness. -/
theorem fs_refuted : ¬ ∀ x, Valid x → member x = false →
    Sb_subst_abs_no_shift.pstep x.t = Sf.pstep x.t ∧
      Sb_subst_abs_no_shift.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t := by
  intro h
  obtain ⟨hv, hm, hne⟩ := fs_step_refuted
  exact hne (h _ hv hm).1

/-- The changed step is a collateral change: P (and Pf) still hold on the witness. -/
theorem fsStepWitness_P : P fsStepWitness ∧ Pf fsStepWitness := by
  unfold P Pf Etna.Holds; decide

/-! ## Free term variables -/

/-- All free term variables of `t` are `< c`. -/
def fvLt : Nat → Term → Bool
  | c, Var y => decide (y < c)
  | c, Abs _ t => fvLt (c + 1) t
  | c, App t1 t2 => fvLt c t1 && fvLt c t2
  | c, TAbs _ t => fvLt c t
  | c, TApp t _ => fvLt c t

/-- The footprint's condition: every β-redex `App (Abs _ _) a` of `t` has an argument `a` closed for
term variables. -/
def redexArgsClosed : Term → Bool
  | Var _ => true
  | Abs _ t => redexArgsClosed t
  | App t1 t2 =>
    redexArgsClosed t1 && redexArgsClosed t2 &&
      (match t1 with
       | Abs _ _ => fvLt 0 t2
       | _ => true)
  | TAbs _ t => redexArgsClosed t
  | TApp t _ => redexArgsClosed t

theorem shift_of_fvLt : ∀ (s : Term) (c : Nat), fvLt c s = true → Impl.shift (c : Int) s = s := by
  intro s
  induction s with
  | Var y => intro c h; simp only [fvLt, decide_eq_true_eq] at h; simp [Impl.shift]; omega
  | Abs T t ih =>
    intro c h
    simp only [fvLt] at h
    simp only [Impl.shift, Int.toNat_natCast]
    rw [Nat.add_comm, ih (c + 1) h]
  | App t1 t2 ih1 ih2 =>
    intro c h
    simp only [fvLt, Bool.and_eq_true] at h
    simp only [Impl.shift, ih1 c h.1, ih2 c h.2]
  | TAbs T t ih => intro c h; simp only [fvLt] at h; simp only [Impl.shift, ih c h]
  | TApp t T ih => intro c h; simp only [fvLt] at h; simp only [Impl.shift, ih c h]

theorem fvLt_shiftTyp : ∀ (s : Term) (k c : Nat), fvLt c (Impl.shiftTyp k s) = fvLt c s := by
  intro s
  induction s <;> intro k c <;> simp_all [Impl.shiftTyp, fvLt]

theorem fvLt_substTyp : ∀ (s : Term) (k : Nat) (T : Typ) (c : Nat),
    fvLt c (Impl.substTyp s k T) = fvLt c s := by
  intro s
  induction s <;> intro k T c <;> simp_all [Impl.substTyp, fvLt]

theorem fvLt_shift : ∀ (s : Term) (k : Int) (c : Nat), fvLt c s = true →
    fvLt (c + 1) (Impl.shift k s) = true := by
  intro s
  induction s with
  | Var y =>
    intro k c h
    simp only [fvLt, decide_eq_true_eq] at h
    simp only [Impl.shift]
    split <;> simp [fvLt] <;> omega
  | Abs T t ih => intro k c h; simp only [fvLt] at h; simp only [Impl.shift, fvLt]; exact ih _ _ h
  | App t1 t2 ih1 ih2 =>
    intro k c h
    simp only [fvLt, Bool.and_eq_true] at h
    simp only [Impl.shift, fvLt, Bool.and_eq_true]
    exact ⟨ih1 k c h.1, ih2 k c h.2⟩
  | TAbs T t ih => intro k c h; simp only [fvLt] at h; simp only [Impl.shift, fvLt]; exact ih k c h
  | TApp t T ih => intro k c h; simp only [fvLt] at h; simp only [Impl.shift, fvLt]; exact ih k c h

theorem fvLt_subst : ∀ (t : Term) (x : Nat) (s : Term) (d : Nat), x ≤ d →
    fvLt (d + 1) t = true → fvLt d s = true → fvLt d (Impl.subst t x s) = true := by
  intro t
  induction t with
  | Var y =>
    intro x s d hx ht hs
    simp only [fvLt, decide_eq_true_eq] at ht
    simp only [Impl.subst]
    by_cases h1 : y < x
    · simp [h1, fvLt]; omega
    · by_cases h2 : y = x
      · simp [h2, hs]
      · simp [h1, h2, fvLt]; omega
  | Abs T t ih =>
    intro x s d hx ht hs
    simp only [fvLt] at ht ⊢
    simp only [Impl.subst, fvLt]
    exact ih _ _ _ (by omega) ht (fvLt_shift s 0 d hs)
  | App t1 t2 ih1 ih2 =>
    intro x s d hx ht hs
    simp only [fvLt, Bool.and_eq_true] at ht
    simp only [Impl.subst, fvLt, Bool.and_eq_true]
    exact ⟨ih1 x s d hx ht.1 hs, ih2 x s d hx ht.2 hs⟩
  | TAbs T t ih =>
    intro x s d hx ht hs
    simp only [fvLt] at ht
    simp only [Impl.subst, fvLt]
    exact ih _ _ _ hx ht (by rw [fvLt_shiftTyp]; exact hs)
  | TApp t T ih =>
    intro x s d hx ht hs
    simp only [fvLt] at ht
    simp only [Impl.subst, fvLt]
    exact ih x s d hx ht hs

/-! ## The base step does not add free term variables -/

theorem impl_pstep_app {t1 t2 : Term} (h1 : ∀ a b, t1 = Abs a b → False) :
    Impl.pstep (App t1 t2) =
      match Impl.pstep t1, Impl.pstep t2 with
      | none, none => none
      | mt1, mt2 => some (App (Impl.fromMaybe t1 mt1) (Impl.fromMaybe t2 mt2)) :=
  Impl.pstep.eq_3 t1 t2 h1

theorem impl_pstep_tapp {t : Term} {T : Typ} (h1 : ∀ a b, t = TAbs a b → False) :
    Impl.pstep (TApp t T) = (Impl.pstep t).bind (fun t' => some (TApp t' T)) :=
  Impl.pstep.eq_6 t T h1

theorem fvLt_fromMaybe {c : Nat} {u : Term} (hu : fvLt c u = true)
    (h : ∀ u', Impl.pstep u = some u' → fvLt c u' = true) :
    fvLt c (Impl.fromMaybe u (Impl.pstep u)) = true := by
  cases hp : Impl.pstep u with
  | none => exact hu
  | some u' => exact h u' hp

theorem fvLt_pstep_app {c : Nat} {t1 t2 t' : Term} (h1 : ∀ a b, t1 = Abs a b → False)
    (ih1 : fvLt c t1 = true → ∀ u', Impl.pstep t1 = some u' → fvLt c u' = true)
    (ih2 : fvLt c t2 = true → ∀ u', Impl.pstep t2 = some u' → fvLt c u' = true)
    (h : fvLt c (App t1 t2) = true) (hs : Impl.pstep (App t1 t2) = some t') :
    fvLt c t' = true := by
  simp only [fvLt, Bool.and_eq_true] at h
  rw [impl_pstep_app h1] at hs
  have e1 := fvLt_fromMaybe h.1 (ih1 h.1)
  have e2 := fvLt_fromMaybe h.2 (ih2 h.2)
  cases hp1 : Impl.pstep t1 <;> cases hp2 : Impl.pstep t2 <;> simp only [hp1, hp2] at hs e1 e2 <;>
    simp at hs <;> subst hs <;> simp_all [fvLt, Impl.fromMaybe]

theorem fvLt_pstep_tapp {c : Nat} {t t' : Term} {T : Typ} (h1 : ∀ a b, t = TAbs a b → False)
    (ih : fvLt c t = true → ∀ u', Impl.pstep t = some u' → fvLt c u' = true)
    (h : fvLt c (TApp t T) = true) (hs : Impl.pstep (TApp t T) = some t') :
    fvLt c t' = true := by
  simp only [fvLt] at h
  rw [impl_pstep_tapp h1] at hs
  cases hp : Impl.pstep t with
  | none => simp [hp] at hs
  | some u =>
    simp only [hp, Option.bind_some, Option.some.injEq] at hs; subst hs; exact ih h u hp

theorem fvLt_pstep : ∀ (t : Term) (c : Nat), fvLt c t = true →
    ∀ t', Impl.pstep t = some t' → fvLt c t' = true
  | Var _, _, _, _, hs => by simp [Impl.pstep] at hs
  | Abs T b, c, h, t', hs => by
    simp only [fvLt] at h
    cases hb : Impl.pstep b with
    | none => simp [Impl.pstep, hb] at hs
    | some b' =>
      simp [Impl.pstep, hb] at hs; subst hs
      exact fvLt_pstep b (c + 1) h b' hb
  | TAbs T b, c, h, t', hs => by
    simp only [fvLt] at h
    cases hb : Impl.pstep b with
    | none => simp [Impl.pstep, hb] at hs
    | some b' =>
      simp [Impl.pstep, hb] at hs; subst hs
      exact fvLt_pstep b c h b' hb
  | App (Abs T b) t2, c, h, t', hs => by
    simp only [fvLt, Bool.and_eq_true] at h
    simp only [Impl.pstep, Option.some.injEq] at hs; subst hs
    exact fvLt_subst _ 0 _ c (Nat.zero_le c)
      (fvLt_fromMaybe h.1 (fvLt_pstep b (c + 1) h.1))
      (fvLt_fromMaybe h.2 (fvLt_pstep t2 c h.2))
  | App (Var y) t2, c, h, t', hs =>
    fvLt_pstep_app (by simp) (fvLt_pstep (Var y) c) (fvLt_pstep t2 c) h hs
  | App (App a b) t2, c, h, t', hs =>
    fvLt_pstep_app (by simp) (fvLt_pstep (App a b) c) (fvLt_pstep t2 c) h hs
  | App (TAbs a b) t2, c, h, t', hs =>
    fvLt_pstep_app (by simp) (fvLt_pstep (TAbs a b) c) (fvLt_pstep t2 c) h hs
  | App (TApp a b) t2, c, h, t', hs =>
    fvLt_pstep_app (by simp) (fvLt_pstep (TApp a b) c) (fvLt_pstep t2 c) h hs
  | TApp (TAbs T b) U, c, h, t', hs => by
    simp only [fvLt] at h
    simp only [Impl.pstep, Option.some.injEq] at hs; subst hs
    rw [fvLt_substTyp]
    exact fvLt_fromMaybe h (fvLt_pstep b c h)
  | TApp (Var y) U, c, h, t', hs =>
    fvLt_pstep_tapp (by simp) (fvLt_pstep (Var y) c) h hs
  | TApp (Abs a b) U, c, h, t', hs =>
    fvLt_pstep_tapp (by simp) (fvLt_pstep (Abs a b) c) h hs
  | TApp (App a b) U, c, h, t', hs =>
    fvLt_pstep_tapp (by simp) (fvLt_pstep (App a b) c) h hs
  | TApp (TApp a b) U, c, h, t', hs =>
    fvLt_pstep_tapp (by simp) (fvLt_pstep (TApp a b) c) h hs

/-! ## The buggy and the base substitution agree on closed arguments -/

theorem subst_eq_of_closed : ∀ (t : Term) (x : Nat) (s : Term), fvLt 0 s = true →
    Sb_subst_abs_no_shift.subst t x s = Impl.subst t x s := by
  intro t
  induction t with
  | Var y => intro x s _; rfl
  | Abs T t ih =>
    intro x s hs
    simp only [Sb_subst_abs_no_shift.subst, Impl.subst]
    rw [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, shift_of_fvLt s 0 hs, ih _ _ hs]
  | App t1 t2 ih1 ih2 =>
    intro x s hs
    simp only [Sb_subst_abs_no_shift.subst, Impl.subst, ih1 x s hs, ih2 x s hs]
  | TAbs T t ih =>
    intro x s hs
    simp only [Sb_subst_abs_no_shift.subst, Impl.subst, shiftTyp_eq]
    rw [ih _ _ (by rw [fvLt_shiftTyp]; exact hs)]
  | TApp t T ih =>
    intro x s hs
    simp only [Sb_subst_abs_no_shift.subst, Impl.subst, ih x s hs]

/-! ## Footprint: closed redex arguments ⇒ the two steps agree -/

theorem sb_pstep_app {t1 t2 : Term} (h1 : ∀ a b, t1 = Abs a b → False) :
    Sb_subst_abs_no_shift.pstep (App t1 t2) =
      match Sb_subst_abs_no_shift.pstep t1, Sb_subst_abs_no_shift.pstep t2 with
      | none, none => none
      | mt1, mt2 => some (App (Sb_subst_abs_no_shift.fromMaybe t1 mt1)
          (Sb_subst_abs_no_shift.fromMaybe t2 mt2)) :=
  Sb_subst_abs_no_shift.pstep.eq_3 t1 t2 h1

theorem sb_pstep_tapp {t : Term} {T : Typ} (h1 : ∀ a b, t = TAbs a b → False) :
    Sb_subst_abs_no_shift.pstep (TApp t T) =
      (Sb_subst_abs_no_shift.pstep t).bind (fun t' => some (TApp t' T)) :=
  Sb_subst_abs_no_shift.pstep.eq_6 t T h1

theorem pstep_eq_app {t1 t2 : Term} (h1 : ∀ a b, t1 = Abs a b → False)
    (ih1 : Sb_subst_abs_no_shift.pstep t1 = Impl.pstep t1)
    (ih2 : Sb_subst_abs_no_shift.pstep t2 = Impl.pstep t2) :
    Sb_subst_abs_no_shift.pstep (App t1 t2) = Impl.pstep (App t1 t2) := by
  rw [sb_pstep_app h1, impl_pstep_app h1, ih1, ih2, fromMaybe_eq]

theorem pstep_eq_tapp {t : Term} {T : Typ} (h1 : ∀ a b, t = TAbs a b → False)
    (ih : Sb_subst_abs_no_shift.pstep t = Impl.pstep t) :
    Sb_subst_abs_no_shift.pstep (TApp t T) = Impl.pstep (TApp t T) := by
  rw [sb_pstep_tapp h1, impl_pstep_tapp h1, ih]

theorem redexArgsClosed_app {t1 t2 : Term} (h : redexArgsClosed (App t1 t2) = true) :
    redexArgsClosed t1 = true ∧ redexArgsClosed t2 = true := by
  simp only [redexArgsClosed, Bool.and_eq_true] at h
  exact h.1

theorem pstep_eq_of_redexArgsClosed : ∀ (t : Term), redexArgsClosed t = true →
    Sb_subst_abs_no_shift.pstep t = Impl.pstep t
  | Var _, _ => rfl
  | Abs T b, h => by
    simp only [redexArgsClosed] at h
    simp only [Sb_subst_abs_no_shift.pstep, Impl.pstep, pstep_eq_of_redexArgsClosed b h]
  | TAbs T b, h => by
    simp only [redexArgsClosed] at h
    simp only [Sb_subst_abs_no_shift.pstep, Impl.pstep, pstep_eq_of_redexArgsClosed b h]
  | App (Abs T b) t2, h => by
    simp only [redexArgsClosed, Bool.and_eq_true] at h
    obtain ⟨⟨hb, h2⟩, hc⟩ := h
    simp only [Sb_subst_abs_no_shift.pstep, Impl.pstep, pstep_eq_of_redexArgsClosed b hb,
      pstep_eq_of_redexArgsClosed t2 h2, fromMaybe_eq]
    rw [subst_eq_of_closed _ _ _ (fvLt_fromMaybe hc (fvLt_pstep t2 0 hc))]
  | App (Var y) t2, h => by
    exact pstep_eq_app (by simp) (pstep_eq_of_redexArgsClosed _ (redexArgsClosed_app h).1)
      (pstep_eq_of_redexArgsClosed t2 (redexArgsClosed_app h).2)
  | App (App a b) t2, h => by
    exact pstep_eq_app (by simp) (pstep_eq_of_redexArgsClosed (App a b) (redexArgsClosed_app h).1)
      (pstep_eq_of_redexArgsClosed t2 (redexArgsClosed_app h).2)
  | App (TAbs a b) t2, h => by
    exact pstep_eq_app (by simp) (pstep_eq_of_redexArgsClosed (TAbs a b) (redexArgsClosed_app h).1)
      (pstep_eq_of_redexArgsClosed t2 (redexArgsClosed_app h).2)
  | App (TApp a b) t2, h => by
    exact pstep_eq_app (by simp) (pstep_eq_of_redexArgsClosed (TApp a b) (redexArgsClosed_app h).1)
      (pstep_eq_of_redexArgsClosed t2 (redexArgsClosed_app h).2)
  | TApp (TAbs T b) U, h => by
    simp only [redexArgsClosed] at h
    simp only [Sb_subst_abs_no_shift.pstep, Impl.pstep, pstep_eq_of_redexArgsClosed b h,
      fromMaybe_eq, substTyp_eq]
  | TApp (Var y) U, h => pstep_eq_tapp (by simp) (pstep_eq_of_redexArgsClosed _ h)
  | TApp (Abs a b) U, h => pstep_eq_tapp (by simp) (pstep_eq_of_redexArgsClosed (Abs a b) h)
  | TApp (App a b) U, h => pstep_eq_tapp (by simp) (pstep_eq_of_redexArgsClosed (App a b) h)
  | TApp (TApp a b) U, h => pstep_eq_tapp (by simp) (pstep_eq_of_redexArgsClosed (TApp a b) h)

/-- **FS quantified**: on inputs whose β-redex arguments are closed for term variables, the
composite (step, input type) of the buggy code is the base code's. -/
theorem fs_of_redexArgsClosed (x : Input) (h : redexArgsClosed x.t = true) :
    Sb_subst_abs_no_shift.pstep x.t = Sf.pstep x.t ∧
      Sb_subst_abs_no_shift.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  ⟨pstep_eq_of_redexArgsClosed x.t h, fs_checker x⟩

/-! ## Factoring: P reads the buggy step through the base checker -/

/-- P is the base property's shape applied to the buggy step: the buggy checker (input type and
reduct check) is the base checker, so the only difference P can see is the step. -/
theorem P_factor (x : Input) :
    P x ↔ Etna.Holds (match Sf.getTyp 40 .Empty x.t with
      | none => none
      | some ty => some (SpecLibSf.mtypeCheck (Sb_subst_abs_no_shift.pstep x.t) ty)) := by
  unfold P
  simp only [SpecSb_subst_abs_no_shift.prop_SinglePreserve, getTyp_eq]
  cases Impl.getTyp 40 .Empty x.t with
  | none => rfl
  | some ty =>
    cases Sb_subst_abs_no_shift.pstep x.t with
    | none => rfl
    | some t' =>
      simp only [SpecLibSb_subst_abs_no_shift.mtypeCheck, SpecLib.mtypeCheck, typeCheck_eq]

theorem P_iff_Pf_of_redexArgsClosed (x : Input) (h : redexArgsClosed x.t = true) : P x ↔ Pf x := by
  rw [P_factor, pstep_eq_of_redexArgsClosed x.t h]
  rfl

/-! ## The footprint and b -/

theorem redexArgsClosed_of_capturedRedex : ∀ (t : Term) (e eb : Env),
    capturedRedex e eb t = true → redexArgsClosed t = false
  | App (Abs _ _) (Var _), _, _, _ => by simp [redexArgsClosed, fvLt]
  | Var _, _, _, h => by simp [capturedRedex] at h
  | Abs _ _, _, _, h => by simp [capturedRedex] at h
  | TAbs _ _, _, _, h => by simp [capturedRedex] at h
  | TApp _ _, _, _, h => by simp [capturedRedex] at h
  | App (Var _) _, _, _, h => by simp [capturedRedex] at h
  | App (App _ _) _, _, _, h => by simp [capturedRedex] at h
  | App (TAbs _ _) _, _, _, h => by simp [capturedRedex] at h
  | App (TApp _ _) _, _, _, h => by simp [capturedRedex] at h
  | App (Abs _ _) (Abs _ _), _, _, h => by simp [capturedRedex] at h
  | App (Abs _ _) (App _ _), _, _, h => by simp [capturedRedex] at h
  | App (Abs _ _) (TAbs _ _), _, _, h => by simp [capturedRedex] at h
  | App (Abs _ _) (TApp _ _), _, _, h => by simp [capturedRedex] at h

theorem redexArgsClosed_of_binderSpine : ∀ (t : Term) (e eb : Env),
    binderSpine e eb t = true → redexArgsClosed t = false
  | Abs _ b, _, _, h => by
    simp only [binderSpine] at h; simp only [redexArgsClosed]
    exact redexArgsClosed_of_binderSpine b _ _ h
  | TAbs _ b, _, _, h => by
    simp only [binderSpine] at h; simp only [redexArgsClosed]
    exact redexArgsClosed_of_binderSpine b _ _ h
  | Var j, e, eb, h =>
    redexArgsClosed_of_capturedRedex (Var j) e eb (by simpa only [binderSpine] using h)
  | App a b, e, eb, h =>
    redexArgsClosed_of_capturedRedex (App a b) e eb (by simpa only [binderSpine] using h)
  | TApp a T, e, eb, h =>
    redexArgsClosed_of_capturedRedex (TApp a T) e eb (by simpa only [binderSpine] using h)

/-- b ⊆ ¬r: every member has a β-redex whose argument is a free variable. -/
theorem redexArgsClosed_of_member (x : Input) (h : member x = true) : redexArgsClosed x.t = false :=
  redexArgsClosed_of_binderSpine x.t .Empty .Empty h

/-- ¬r is not an exact footprint: `λa:⊤. (λb:⊤. b) a` has a free redex argument, but no inner λ
captures it, and the two steps agree. -/
def notClosedWitness : Input := ⟨Abs Top (App (Abs Top (Var 0)) (Var 0))⟩

theorem notClosed_sameStep :
    Valid notClosedWitness ∧ member notClosedWitness = false ∧
      redexArgsClosed notClosedWitness.t = false ∧
      Sb_subst_abs_no_shift.pstep notClosedWitness.t = Sf.pstep notClosedWitness.t := by
  unfold Valid; decide

/-! ## ¬r ∖ b: predicate incompleteness (non-members that fail P), from OUTCOME.md's gap groups -/

/-- Group 1: the argument is not a variable. -/
def gap1 : Input := ⟨Abs (All Top (TVar 0)) (App (Abs Top (Abs Top (Var 1))) (TApp (Var 0) Top))⟩

/-- Group 2: the captured occurrence is used in an application. -/
def gap2 : Input :=
  ⟨Abs (Arr Top Top) (App (Abs (Arr Top Top) (TAbs (Arr (Arr Top Top) Top)
    (Abs (TVar 0) (App (Var 0) (Var 1))))) (Var 0))⟩

/-- Group 3: a further redex is contracted in parallel. -/
def gap3 : Input :=
  ⟨Abs (Arr Top Top) (App (Abs (Arr Top Top) (Abs Top (App (Abs (Arr Top Top) (Var 2)) (Var 1))))
    (Var 0))⟩

theorem gap_incomplete :
    (Valid gap1 ∧ member gap1 = false ∧ redexArgsClosed gap1.t = false ∧ ¬ P gap1) ∧
    (Valid gap2 ∧ member gap2 = false ∧ redexArgsClosed gap2.t = false ∧ ¬ P gap2) ∧
    (Valid gap3 ∧ member gap3 = false ∧ redexArgsClosed gap3.t = false ∧ ¬ P gap3) := by
  unfold Valid P Etna.Holds; decide

end SystemF.Claims.subst_abs_no_shift.FS
