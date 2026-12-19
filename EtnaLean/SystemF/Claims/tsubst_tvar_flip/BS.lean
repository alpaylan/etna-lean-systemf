import EtnaLean.SystemF.Claims.tsubst_tvar_flip.Pred
import EtnaLean.SystemF.Claims.tsubst_tvar_flip.Bridge
import EtnaLean.SystemF.Lib.Rel
/-!
# SystemF/tsubst_tvar_flip: bug soundness (BS)

`∀ x, Valid x → member x = true → ¬ P x`, over the buggy code `SystemF.Sb_tsubst_tvar_flip`
(both its step and its checker).

* Clause (1) of `member`: the input has a redex, so `pstep` steps (`pstep_isSome_of_hasRedex`), and
  the checker's type `T` for the input is not closed. The reduct's check ends in
  `subCheck 1000 .Empty _ T`, and a successful `subCheck` has closed sides
  (`Lib.sub_of_subCheck`, `Lib.Sub.wf`, via the bridge `Bridge.subCheck_eq`), so it fails.
* Clause (2): the input's only redex is `TApp (TAbs _ body) _` under `n ≥ 1` `TAbs`, with an
  annotation of `body` mentioning index `n`. `pstep` contracts this redex in place
  (`step_of_polyRedex`), the buggy `tsubst` keeps every index above its cutoff
  (`tsubst_keeps_index`), so the reduct has an annotation that is not closed in its scope; and the
  buggy `getTyp` only accepts terms whose annotations are all closed in their scope
  (`getTyp_annotClosed`), so the reduct's `getTyp 1000` is `none`.
-/

namespace SystemF.Claims.tsubst_tvar_flip
open SystemF Typ Term Env SystemF.Sb_tsubst_tvar_flip

/-- Every annotation of the term (an `Abs` type, a `TAbs` bound, a `TApp` argument) is closed
under the `k` type variables in scope outside the term plus the `TAbs`s above it. -/
def annotClosed : Nat → Term → Bool
  | _, Var _ => true
  | k, Abs ty t => Lib.tcl k ty && annotClosed k t
  | k, App t1 t2 => annotClosed k t1 && annotClosed k t2
  | k, TAbs ty t => Lib.tcl k ty && annotClosed (k + 1) t
  | k, TApp t ty => annotClosed k t && Lib.tcl k ty

/-! ## The blind helpers in terms of closedness -/

theorem typMentionsUnbound_eq (k : Nat) (ty : Typ) : typMentionsUnbound k ty = !Lib.tcl k ty := by
  induction ty generalizing k with
  | Top => rfl
  | TVar y => simp only [typMentionsUnbound, Lib.tcl]; by_cases h : k ≤ y <;> simp [h] <;> omega
  | Arr a b iha ihb => simp only [typMentionsUnbound, Lib.tcl, iha, ihb, Bool.not_and]
  | All a b iha ihb => simp only [typMentionsUnbound, Lib.tcl, iha, ihb, Bool.not_and]

theorem tcl_false_of_typMentionsIndex {k : Nat} {ty : Typ} (h : typMentionsIndex k ty = true) :
    Lib.tcl k ty = false := by
  induction ty generalizing k with
  | Top => simp [typMentionsIndex] at h
  | TVar y => simp_all [typMentionsIndex, Lib.tcl]
  | Arr a b iha ihb =>
    simp only [typMentionsIndex, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [Lib.tcl, iha h]
    · simp [Lib.tcl, ihb h]
  | All a b iha ihb =>
    simp only [typMentionsIndex, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [Lib.tcl, iha h]
    · simp [Lib.tcl, ihb h]

theorem annotClosed_false_of_annotMentionsIndex {k : Nat} {t : Term}
    (h : annotMentionsIndex k t = true) : annotClosed k t = false := by
  induction t generalizing k with
  | Var _ => simp [annotMentionsIndex] at h
  | Abs ty t ih =>
    simp only [annotMentionsIndex, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [annotClosed, tcl_false_of_typMentionsIndex h]
    · simp [annotClosed, ih h]
  | App t1 t2 ih1 ih2 =>
    simp only [annotMentionsIndex, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [annotClosed, ih1 h]
    · simp [annotClosed, ih2 h]
  | TAbs ty t ih =>
    simp only [annotMentionsIndex, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [annotClosed, tcl_false_of_typMentionsIndex h]
    · simp [annotClosed, ih h]
  | TApp t ty ih =>
    simp only [annotMentionsIndex, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [annotClosed, ih h]
    · simp [annotClosed, tcl_false_of_typMentionsIndex h]

/-! ## The buggy substitution keeps every index above its cutoff -/

theorem tsubst_keeps_index {k x : Nat} {ty : Typ} (A : Typ) (hx : x < k)
    (h : typMentionsIndex k ty = true) : typMentionsIndex k (tsubst ty x A) = true := by
  induction ty generalizing k x A with
  | Top => simp [typMentionsIndex] at h
  | TVar y =>
    simp only [typMentionsIndex, decide_eq_true_eq] at h
    subst h
    have h1 : ¬ y < x := by omega
    have h2 : y ≠ x := by omega
    simp [tsubst, h1, h2, typMentionsIndex]
  | Arr a b iha ihb =>
    simp only [typMentionsIndex, Bool.or_eq_true] at h
    simp only [tsubst, typMentionsIndex, Bool.or_eq_true]
    rcases h with h | h
    · exact Or.inl (iha A hx h)
    · exact Or.inr (ihb A hx h)
  | All a b iha ihb =>
    simp only [typMentionsIndex, Bool.or_eq_true] at h
    simp only [tsubst, typMentionsIndex, Bool.or_eq_true]
    rcases h with h | h
    · exact Or.inl (iha A hx h)
    · exact Or.inr (ihb _ (by omega) h)

theorem substTyp_keeps_index {k x : Nat} {t : Term} (A : Typ) (hx : x < k)
    (h : annotMentionsIndex k t = true) : annotMentionsIndex k (substTyp t x A) = true := by
  induction t generalizing k x A with
  | Var _ => simp [annotMentionsIndex] at h
  | Abs ty t ih =>
    simp only [annotMentionsIndex, Bool.or_eq_true] at h
    simp only [substTyp, annotMentionsIndex, Bool.or_eq_true]
    rcases h with h | h
    · exact Or.inl (tsubst_keeps_index A hx h)
    · exact Or.inr (ih A hx h)
  | App t1 t2 ih1 ih2 =>
    simp only [annotMentionsIndex, Bool.or_eq_true] at h
    simp only [substTyp, annotMentionsIndex, Bool.or_eq_true]
    rcases h with h | h
    · exact Or.inl (ih1 A hx h)
    · exact Or.inr (ih2 A hx h)
  | TAbs ty t ih =>
    simp only [annotMentionsIndex, Bool.or_eq_true] at h
    simp only [substTyp, annotMentionsIndex, Bool.or_eq_true]
    rcases h with h | h
    · exact Or.inl (tsubst_keeps_index A hx h)
    · exact Or.inr (ih _ (by omega) h)
  | TApp t ty ih =>
    simp only [annotMentionsIndex, Bool.or_eq_true] at h
    simp only [substTyp, annotMentionsIndex, Bool.or_eq_true]
    rcases h with h | h
    · exact Or.inl (ih A hx h)
    · exact Or.inr (tsubst_keeps_index A hx h)

/-! ## The overlapping patterns: `App t1 t2` with `t1` not an `Abs`, `TApp t ty` with `t` not a
`TAbs` -/

section Overlap
variable {t1 t2 t : Term} {ty : Typ}

theorem hasRedex_app (h1 : ∀ a b, t1 ≠ Abs a b) :
    hasRedex (App t1 t2) = (hasRedex t1 || hasRedex t2) := by
  cases t1 <;> first | exact absurd rfl (h1 _ _) | rfl

theorem redexCount_app (h1 : ∀ a b, t1 ≠ Abs a b) :
    redexCount (App t1 t2) = redexCount t1 + redexCount t2 := by
  cases t1 <;> first | exact absurd rfl (h1 _ _) | rfl

theorem hasRedex_tapp (h1 : ∀ a b, t ≠ TAbs a b) : hasRedex (TApp t ty) = hasRedex t := by
  cases t <;> first | exact absurd rfl (h1 _ _) | rfl

theorem redexCount_tapp (h1 : ∀ a b, t ≠ TAbs a b) : redexCount (TApp t ty) = redexCount t := by
  cases t <;> first | exact absurd rfl (h1 _ _) | rfl

theorem polyRedex_tapp {n : Nat} (h1 : ∀ a b, t ≠ TAbs a b) :
    polyRedexMentionsOutermost n (TApp t ty) = polyRedexMentionsOutermost n t := by
  cases t <;> first | exact absurd rfl (h1 _ _) | rfl

theorem pstep_app_none (h1 : ∀ a b, t1 ≠ Abs a b) (ha : pstep t1 = none) (hb : pstep t2 = none) :
    pstep (App t1 t2) = none := by
  rw [pstep.eq_3 _ _ (fun a b hab => h1 a b hab), ha, hb]

theorem pstep_app_some (h1 : ∀ a b, t1 ≠ Abs a b)
    (h : (pstep t1).isSome = true ∨ (pstep t2).isSome = true) :
    pstep (App t1 t2) = some (App (fromMaybe t1 (pstep t1)) (fromMaybe t2 (pstep t2))) := by
  rw [pstep.eq_3 _ _ (fun a b hab => h1 a b hab)]
  cases ha : pstep t1 <;> cases hb : pstep t2 <;> simp_all

theorem pstep_tapp (h1 : ∀ a b, t ≠ TAbs a b) :
    pstep (TApp t ty) = (pstep t).map (fun t' => TApp t' ty) := by
  rw [pstep.eq_6 _ _ (fun a b hab => h1 a b hab)]
  cases pstep t <;> rfl

end Overlap

theorem pstep_abs (ty : Typ) (t : Term) : pstep (Abs ty t) = (pstep t).map (Abs ty) := by
  rw [pstep.eq_1]; cases pstep t <;> rfl

theorem pstep_tabs (ty : Typ) (t : Term) : pstep (TAbs ty t) = (pstep t).map (TAbs ty) := by
  rw [pstep.eq_4]; cases pstep t <;> rfl

/-! ## Redexes and `pstep` -/

theorem pstep_isSome_of_hasRedex {t : Term} (h : hasRedex t = true) : (pstep t).isSome = true := by
  induction t with
  | Var _ => simp [hasRedex] at h
  | Abs ty t ih => simp only [hasRedex] at h; simp [pstep_abs, ih h]
  | TAbs ty t ih => simp only [hasRedex] at h; simp [pstep_tabs, ih h]
  | App t1 t2 ih1 ih2 =>
    by_cases hab : ∃ a b, t1 = Abs a b
    · obtain ⟨a, b, rfl⟩ := hab; rfl
    · have h1 : ∀ a b, t1 ≠ Abs a b := fun a b hab' => hab ⟨a, b, hab'⟩
      rw [hasRedex_app h1, Bool.or_eq_true] at h
      rw [pstep_app_some h1 (h.imp ih1 ih2)]; rfl
  | TApp t ty ih =>
    by_cases hab : ∃ a b, t = TAbs a b
    · obtain ⟨a, b, rfl⟩ := hab; rfl
    · have h1 : ∀ a b, t ≠ TAbs a b := fun a b hab' => hab ⟨a, b, hab'⟩
      rw [hasRedex_tapp h1] at h
      simp [pstep_tapp h1, ih h]

theorem pstep_none_of_redexCount {t : Term} (h : redexCount t = 0) : pstep t = none := by
  induction t with
  | Var _ => rfl
  | Abs ty t ih => simp only [redexCount] at h; simp [pstep_abs, ih h]
  | TAbs ty t ih => simp only [redexCount] at h; simp [pstep_tabs, ih h]
  | App t1 t2 ih1 ih2 =>
    by_cases hab : ∃ a b, t1 = Abs a b
    · obtain ⟨a, b, rfl⟩ := hab; simp [redexCount] at h
    · have h1 : ∀ a b, t1 ≠ Abs a b := fun a b hab' => hab ⟨a, b, hab'⟩
      rw [redexCount_app h1] at h
      exact pstep_app_none h1 (ih1 (by omega)) (ih2 (by omega))
  | TApp t ty ih =>
    by_cases hab : ∃ a b, t = TAbs a b
    · obtain ⟨a, b, rfl⟩ := hab; simp [redexCount] at h
    · have h1 : ∀ a b, t ≠ TAbs a b := fun a b hab' => hab ⟨a, b, hab'⟩
      rw [redexCount_tapp h1] at h
      simp [pstep_tapp h1, ih h]

theorem redexCount_pos_of_polyRedex {n : Nat} {t : Term}
    (h : polyRedexMentionsOutermost n t = true) : 0 < redexCount t := by
  induction t generalizing n with
  | Var _ => simp [polyRedexMentionsOutermost] at h
  | Abs ty t ih => simp only [polyRedexMentionsOutermost] at h; simp [redexCount, ih h]
  | TAbs ty t ih => simp only [polyRedexMentionsOutermost] at h; simp [redexCount, ih h]
  | App t1 t2 ih1 ih2 =>
    simp only [polyRedexMentionsOutermost, Bool.or_eq_true] at h
    by_cases hab : ∃ a b, t1 = Abs a b
    · obtain ⟨a, b, rfl⟩ := hab; simp [redexCount]; omega
    · have h1 : ∀ a b, t1 ≠ Abs a b := fun a b hab' => hab ⟨a, b, hab'⟩
      rw [redexCount_app h1]
      rcases h with h | h
      · have := ih1 h; omega
      · have := ih2 h; omega
  | TApp t ty ih =>
    by_cases hab : ∃ a b, t = TAbs a b
    · obtain ⟨a, b, rfl⟩ := hab; simp [redexCount]; omega
    · have h1 : ∀ a b, t ≠ TAbs a b := fun a b hab' => hab ⟨a, b, hab'⟩
      rw [polyRedex_tapp h1] at h
      rw [redexCount_tapp h1]
      exact ih h

/-- Clause (2): the single redex is contracted in place and the reduct has an annotation that
is not closed in its scope (`n` counts the `TAbs`s above). -/
theorem step_of_polyRedex {t : Term} {n : Nat} (hc : redexCount t = 1)
    (hp : polyRedexMentionsOutermost n t = true) :
    ∃ t', pstep t = some t' ∧ annotClosed n t' = false := by
  induction t generalizing n with
  | Var _ => simp [polyRedexMentionsOutermost] at hp
  | Abs ty t ih =>
    simp only [redexCount] at hc
    simp only [polyRedexMentionsOutermost] at hp
    obtain ⟨t', hs, ha⟩ := ih hc hp
    exact ⟨Abs ty t', by simp [pstep_abs, hs], by simp [annotClosed, ha]⟩
  | TAbs ty t ih =>
    simp only [redexCount] at hc
    simp only [polyRedexMentionsOutermost] at hp
    obtain ⟨t', hs, ha⟩ := ih hc hp
    exact ⟨TAbs ty t', by simp [pstep_tabs, hs], by simp [annotClosed, ha]⟩
  | App t1 t2 ih1 ih2 =>
    simp only [polyRedexMentionsOutermost, Bool.or_eq_true] at hp
    by_cases hab : ∃ a b, t1 = Abs a b
    · obtain ⟨a, b, rfl⟩ := hab
      simp only [redexCount] at hc
      simp only [polyRedexMentionsOutermost] at hp
      rcases hp with hp | hp
      · have := redexCount_pos_of_polyRedex hp; omega
      · have := redexCount_pos_of_polyRedex hp; omega
    · have h1 : ∀ a b, t1 ≠ Abs a b := fun a b hab' => hab ⟨a, b, hab'⟩
      rw [redexCount_app h1] at hc
      rcases hp with hp | hp
      · have := redexCount_pos_of_polyRedex hp
        obtain ⟨t1', hs, ha⟩ := ih1 (by omega) hp
        have h2 := pstep_none_of_redexCount (t := t2) (by omega)
        refine ⟨App t1' t2, ?_, by simp [annotClosed, ha]⟩
        rw [pstep_app_some h1 (by simp [hs]), hs, h2]; rfl
      · have := redexCount_pos_of_polyRedex hp
        obtain ⟨t2', hs, ha⟩ := ih2 (by omega) hp
        have h2 := pstep_none_of_redexCount (t := t1) (by omega)
        refine ⟨App t1 t2', ?_, by simp [annotClosed, ha]⟩
        rw [pstep_app_some h1 (by simp [hs]), hs, h2]; rfl
  | TApp t ty ih =>
    by_cases hab : ∃ a b, t = TAbs a b
    · obtain ⟨a, body, rfl⟩ := hab
      simp only [redexCount] at hc
      simp only [polyRedexMentionsOutermost, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hp
      have hb := pstep_none_of_redexCount (t := body) (by omega)
      refine ⟨substTyp body 0 ty, by simp [pstep, hb, fromMaybe], ?_⟩
      rcases hp with ⟨hn, hm⟩ | hp
      · exact annotClosed_false_of_annotMentionsIndex (substTyp_keeps_index ty hn hm)
      · have := redexCount_pos_of_polyRedex hp; omega
    · have h1 : ∀ a b, t ≠ TAbs a b := fun a b hab' => hab ⟨a, b, hab'⟩
      rw [redexCount_tapp h1] at hc
      rw [polyRedex_tapp h1] at hp
      obtain ⟨t', hs, ha⟩ := ih hc hp
      exact ⟨TApp t' ty, by simp [pstep_tapp h1, hs], by simp [annotClosed, ha]⟩

/-! ## What the buggy checker accepts -/

/-- A successful buggy `subCheck` has closed sides (the buggy `subCheck` is the base one). -/
theorem subCheck_closed {n : Nat} {e : Env} {a b : Typ} (h : subCheck n e a b = true) :
    Lib.tcl (Lib.nb e) a = true ∧ Lib.tcl (Lib.nb e) b = true := by
  rw [Bridge.subCheck_eq] at h
  have hw := (Lib.sub_of_subCheck h).wf
  rw [Lib.wfTyp_eq, Lib.wfTyp_eq] at hw
  exact hw.2

/-- The buggy `getTyp` accepts only terms whose annotations are closed in their scope: each `Abs`
type and `TAbs` bound reaches the `wfEnv` check at a `Var` leaf below it, each `TApp` argument is
a side of a successful `subCheck`. -/
theorem getTyp_annotClosed {f : Nat} {e : Env} {t : Term} {T : Typ} (h : getTyp f e t = some T) :
    Impl.wfEnv e = true ∧ annotClosed (Lib.nb e) t = true := by
  induction t generalizing e T with
  | Var x =>
    simp only [getTyp] at h
    split at h
    · rename_i hwf
      rw [Bridge.wfEnv_eq] at hwf
      exact ⟨hwf, rfl⟩
    · simp at h
  | Abs T1 t ih =>
    simp only [getTyp] at h
    split at h
    · rename_i T2 h2
      have a := ih h2
      simp only [Lib.wfEnv_evar, Bool.and_eq_true, Lib.nb, Lib.wfTyp_eq] at a
      simp only [annotClosed, Bool.and_eq_true]
      exact ⟨a.1.2, a.1.1, a.2⟩
    · simp at h
  | App t1 t2 ih1 ih2 =>
    simp only [getTyp] at h
    split at h
    · simp at h
    · rename_i T1 h1
      split at h
      · split at h
        · rename_i T2 h2
          have a1 := ih1 h1
          have a2 := ih2 h2
          simp only [annotClosed, Bool.and_eq_true]
          exact ⟨a1.1, a1.2, a2.2⟩
        · simp at h
      · simp at h
  | TAbs T1 t ih =>
    simp only [getTyp] at h
    split at h
    · rename_i T2 h2
      have a := ih h2
      simp only [Lib.wfEnv_ebound, Bool.and_eq_true, Lib.nb, Lib.wfTyp_eq] at a
      simp only [annotClosed, Bool.and_eq_true]
      exact ⟨a.1.2, a.1.1, a.2⟩
    · simp at h
  | TApp t1 T2 ih =>
    simp only [getTyp] at h
    split at h
    · rename_i T1 h1
      split at h
      · split at h
        · rename_i hs
          have a := ih h1
          simp only [annotClosed, Bool.and_eq_true]
          exact ⟨a.1, a.2, (subCheck_closed hs).1⟩
        · simp at h
      · simp at h
    · simp at h

/-- The reduct check fails when the expected type is not closed. -/
theorem typeCheck_false_of_open {t : Term} {T : Typ} (h : Lib.tcl 0 T = false) :
    typeCheck .Empty t T = false := by
  unfold typeCheck
  split
  · rename_i T' _
    cases hs : subCheck 1000 .Empty T' T
    · rfl
    · have := (subCheck_closed hs).2
      simp only [Lib.nb] at this
      rw [h] at this; cases this
  · rfl

/-- The reduct check fails when the reduct has an annotation that is not closed in its scope. -/
theorem typeCheck_false_of_annot {t : Term} {T : Typ} (h : annotClosed 0 t = false) :
    typeCheck .Empty t T = false := by
  unfold typeCheck
  split
  · rename_i T' hT
    have := (getTyp_annotClosed hT).2
    simp only [Lib.nb] at this
    rw [h] at this; cases this
  · rfl

/-! ## BS -/

theorem bs : ∀ x, Valid x → member x = true → ¬ P x := by
  intro x hv hm hP
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hv
  -- the step and the failing reduct check
  have hfail : ∃ t', pstep x.t = some t' ∧ typeCheck .Empty t' T = false := by
    simp only [member, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
    rcases hm with ⟨hr, he⟩ | ⟨hc, hp⟩
    · obtain ⟨t', hs⟩ := Option.isSome_iff_exists.mp (pstep_isSome_of_hasRedex hr)
      refine ⟨t', hs, typeCheck_false_of_open ?_⟩
      simp only [checkerTypeEscapes, hT, typMentionsUnbound_eq, Bool.not_eq_true'] at he
      exact he
    · obtain ⟨t', hs, ha⟩ := step_of_polyRedex hc hp
      exact ⟨t', hs, typeCheck_false_of_annot ha⟩
  obtain ⟨t', hs, hf⟩ := hfail
  apply hP
  simp only [SpecSb_tsubst_tvar_flip.prop_SinglePreserve, hT, hs,
    SpecLibSb_tsubst_tvar_flip.mtypeCheck, hf]

end SystemF.Claims.tsubst_tvar_flip
