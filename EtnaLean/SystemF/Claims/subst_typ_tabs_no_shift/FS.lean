import EtnaLean.SystemF.Claims.subst_typ_tabs_no_shift.Bridge
import EtnaLean.SystemF.Claims.subst_typ_tabs_no_shift.Pred
import EtnaLean.SystemF.Variants.SpecSb_subst_typ_tabs_no_shift
import EtnaLean.SystemF.Variants.SpecSf
import EtnaLean.SystemF.Lib.Preserve
/-!
# SystemF/subst_typ_tabs_no_shift: fix soundness and its quantification

The mutation changes only the `TAbs` clause of `substTyp` (the type argument is not `tshift 0`-ed
when the substitution goes under a type binder). The checker does not call `substTyp`, so:

* **FS-checker is trivial** (`fs_checker`): `Sb.getTyp = Sf.getTyp` for every input
  (`Bridge.getTyp_eq`); likewise `Sb.typeCheck = Sf.typeCheck`, so there are no reduct-side
  checker differences, and `P` reads the buggy code only through `Sb.pstep` (`P_factor`).
* **FS-step** is about `pstep` alone. The changed clause matters only when a type β-redex
  `TApp (TAbs _ body) ty` has a type argument with a free variable (otherwise `tshift 0 ty = ty`)
  and a (stepped) body with a `TAbs`. A pure, syntactic sufficient condition is `tyRedexesSafe`:
  every type β-redex of the input has a closed argument or a `TAbs`-free body
  (`pstep_eq_of_tyRedexesSafe`, for every term). b lies inside its complement
  (`tyRedexesSafe_false_of_member`), and the condition is not exact (witnesses in `Claims.lean`).
-/

namespace SystemF.Claims.subst_typ_tabs_no_shift.FS
open SystemF Typ Term Env

/-! ## The checker: trivial component -/

theorem mtypeCheck_eq :
    SpecLibSb_subst_typ_tabs_no_shift.mtypeCheck = SpecLibSf.mtypeCheck := by
  funext o ty
  cases o <;> simp [SpecLibSb_subst_typ_tabs_no_shift.mtypeCheck, SpecLib.mtypeCheck,
    Bridge.typeCheck_eq]

/-- **FS-checker**, for every input (not only `member x = false`): the buggy checker is the base
checker. -/
theorem fs_checker (x : Input) :
    Sb_subst_typ_tabs_no_shift.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t := by
  rw [Bridge.getTyp_eq]

/-- **Factoring lemma**: `P` (on the buggy code) is `SinglePreserve` with the base checker applied
to the buggy step, so it reads the buggy code only through `Sb.pstep`. -/
theorem P_factor (x : Input) :
    P x ↔ Etna.Holds (match Sf.getTyp 40 .Empty x.t with
      | none => none
      | some ty => some (SpecLibSf.mtypeCheck (Sb_subst_typ_tabs_no_shift.pstep x.t) ty)) := by
  unfold P SpecSb_subst_typ_tabs_no_shift.prop_SinglePreserve
  rw [Bridge.getTyp_eq, mtypeCheck_eq]
  cases Impl.getTyp 40 .Empty x.t <;> rfl

/-- When the steps agree, `P` and `Pf` agree. -/
theorem P_iff_Pf_of_pstep_eq (x : Input)
    (h : Sb_subst_typ_tabs_no_shift.pstep x.t = Sf.pstep x.t) : P x ↔ Pf x := by
  rw [P_factor, h]
  unfold Pf Spec.prop_SinglePreserve
  cases Impl.getTyp 40 .Empty x.t <;> rfl

/-! ## When the buggy `substTyp` is the base one -/

/-- The term has no `TAbs`. -/
def noTAbs : Term → Bool
  | Var _ => true
  | Abs _ t => noTAbs t
  | App t1 t2 => noTAbs t1 && noTAbs t2
  | TAbs _ _ => false
  | TApp t _ => noTAbs t

theorem tshift_closed {k : Nat} {U : Typ} (h : typHasFree k U = false) : Impl.tshift k U = U := by
  induction U generalizing k with
  | Top => rfl
  | TVar i => simp only [typHasFree, decide_eq_false_iff_not] at h; simp [Impl.tshift, h]
  | Arr a b iha ihb =>
    simp only [typHasFree, Bool.or_eq_false_iff] at h
    simp [Impl.tshift, iha h.1, ihb h.2]
  | All a b iha ihb =>
    simp only [typHasFree, Bool.or_eq_false_iff] at h
    simp [Impl.tshift, iha h.1, Nat.add_comm 1 k, ihb h.2]

/-- With a closed type argument the missing shift is the identity. -/
theorem substTyp_eq_of_closed {U : Typ} (hU : typHasFree 0 U = false) (t : Term) (x : Nat) :
    Sb_subst_typ_tabs_no_shift.substTyp t x U = Impl.substTyp t x U := by
  induction t generalizing x with
  | Var y => rfl
  | Abs a b ih => simp [Sb_subst_typ_tabs_no_shift.substTyp, Impl.substTyp, ih, Bridge.tsubst_eq]
  | App a b iha ihb =>
    simp [Sb_subst_typ_tabs_no_shift.substTyp, Impl.substTyp, iha, ihb]
  | TAbs a b ih =>
    simp [Sb_subst_typ_tabs_no_shift.substTyp, Impl.substTyp, ih, Bridge.tsubst_eq,
      tshift_closed hU]
  | TApp a b ih => simp [Sb_subst_typ_tabs_no_shift.substTyp, Impl.substTyp, ih, Bridge.tsubst_eq]

/-- On a `TAbs`-free term the changed clause is never reached. -/
theorem substTyp_eq_of_noTAbs {t : Term} (h : noTAbs t = true) (x : Nat) (U : Typ) :
    Sb_subst_typ_tabs_no_shift.substTyp t x U = Impl.substTyp t x U := by
  induction t generalizing x with
  | Var y => rfl
  | Abs a b ih =>
    simp [Sb_subst_typ_tabs_no_shift.substTyp, Impl.substTyp, ih h, Bridge.tsubst_eq]
  | App a b iha ihb =>
    simp only [noTAbs, Bool.and_eq_true] at h
    simp [Sb_subst_typ_tabs_no_shift.substTyp, Impl.substTyp, iha h.1, ihb h.2]
  | TAbs _ _ => simp [noTAbs] at h
  | TApp a b ih =>
    simp [Sb_subst_typ_tabs_no_shift.substTyp, Impl.substTyp, ih h, Bridge.tsubst_eq]

theorem noTAbs_shift {t : Term} (h : noTAbs t = true) (x : Int) : noTAbs (Impl.shift x t) = true := by
  induction t generalizing x with
  | Var y => simp only [Impl.shift]; split <;> rfl
  | Abs _ _ ih => exact ih h _
  | App _ _ iha ihb =>
    simp only [noTAbs, Bool.and_eq_true] at h
    simp only [Impl.shift, noTAbs, iha h.1, ihb h.2, Bool.and_self]
  | TAbs _ _ => simp [noTAbs] at h
  | TApp _ _ ih => exact ih h x

theorem noTAbs_substTyp {t : Term} (h : noTAbs t = true) (c : Nat) (U : Typ) :
    noTAbs (Impl.substTyp t c U) = true := by
  induction t generalizing c U with
  | Var _ => rfl
  | Abs _ _ ih => exact ih h _ _
  | App _ _ iha ihb =>
    simp only [noTAbs, Bool.and_eq_true] at h
    simp only [Impl.substTyp, noTAbs, iha h.1, ihb h.2, Bool.and_self]
  | TAbs _ _ => simp [noTAbs] at h
  | TApp _ _ ih => exact ih h _ _

theorem noTAbs_subst {t u : Term} (h : noTAbs t = true) (hu : noTAbs u = true) (x : Nat) :
    noTAbs (Impl.subst t x u) = true := by
  induction t generalizing x u with
  | Var y =>
    simp only [Impl.subst]
    split
    · rfl
    · split
      · exact hu
      · rfl
  | Abs _ _ ih => exact ih h (noTAbs_shift hu 0) _
  | App _ _ iha ihb =>
    simp only [noTAbs, Bool.and_eq_true] at h
    simp only [Impl.subst, noTAbs, iha h.1 hu, ihb h.2 hu, Bool.and_self]
  | TAbs _ _ => simp [noTAbs] at h
  | TApp _ _ ih => exact ih h hu x

theorem noTAbs_fromMaybe {t : Term} (h : noTAbs t = true)
    (ih : noTAbs t = true → ∀ t', Impl.pstep t = some t' → noTAbs t' = true) :
    noTAbs (Impl.fromMaybe t (Impl.pstep t)) = true := by
  cases hs : Impl.pstep t with
  | none => exact h
  | some t' => exact ih h t' hs

/-- The base step keeps a term `TAbs`-free. -/
theorem noTAbs_pstep : ∀ (t : Term), noTAbs t = true → ∀ t', Impl.pstep t = some t' →
    noTAbs t' = true := by
  intro t
  induction t using Impl.pstep.induct with
  | case1 ty t ih =>
    intro h t' hs
    obtain ⟨b, hb, rfl⟩ := Lib.pstep_abs_some hs
    exact ih h b hb
  | case2 a t1 t2 ih1 ih2 =>
    intro h t' hs
    simp only [noTAbs, Bool.and_eq_true] at h
    rw [Impl.pstep.eq_2] at hs
    cases hs
    exact noTAbs_subst (noTAbs_fromMaybe h.1 ih1) (noTAbs_fromMaybe h.2 ih2) 0
  | case3 t1 t2 hne _ _ ih1 ih2 | case4 t1 t2 hne _ ih1 ih2 =>
    intro h t' hs
    simp only [noTAbs, Bool.and_eq_true] at h
    rw [Lib.pstep_app_some (fun a b hab => hne a b hab) hs]
    simp only [noTAbs, noTAbs_fromMaybe h.1 ih1, noTAbs_fromMaybe h.2 ih2, Bool.and_self]
  | case5 => intro h; simp [noTAbs] at h
  | case6 => intro h; simp [noTAbs] at h
  | case7 t ty hne ih =>
    intro h t' hs
    obtain ⟨b, hb, rfl⟩ := Lib.pstep_tapp_some (fun a b hab => hne a b hab) hs
    exact ih h b hb
  | case8 t h1 h2 h3 h4 h5 h6 =>
    intro _ t' hs
    rw [Impl.pstep.eq_7 t h1 h2 h3 h4 h5 h6] at hs
    cases hs

/-! ## The step: a syntactic sufficient condition -/

/-- A type application `TApp t ty` is harmless for the mutation: it is not a redex, or its
argument is closed, or its body has no `TAbs`. -/
def tyRedexSafe : Term → Typ → Bool
  | TAbs _ body, ty => !typHasFree 0 ty || noTAbs body
  | _, _ => true

/-- Every type β-redex `TApp (TAbs _ body) ty` of the term has a closed `ty` or a `TAbs`-free
`body`. -/
def tyRedexesSafe : Term → Bool
  | Var _ => true
  | Abs _ t => tyRedexesSafe t
  | App t1 t2 => tyRedexesSafe t1 && tyRedexesSafe t2
  | TAbs _ t => tyRedexesSafe t
  | TApp t ty => tyRedexSafe t ty && tyRedexesSafe t

/-- **FS-step under `tyRedexesSafe`**, for every term. -/
theorem pstep_eq_of_tyRedexesSafe : ∀ (t : Term), tyRedexesSafe t = true →
    Sb_subst_typ_tabs_no_shift.pstep t = Impl.pstep t := by
  intro t
  induction t using Sb_subst_typ_tabs_no_shift.pstep.induct with
  | case1 ty t ih =>
    intro h
    rw [Sb_subst_typ_tabs_no_shift.pstep.eq_1, Impl.pstep.eq_1, ih h]
  | case2 a t1 t2 ih1 ih2 =>
    intro h
    simp only [tyRedexesSafe, Bool.and_eq_true] at h
    rw [Sb_subst_typ_tabs_no_shift.pstep.eq_2, Impl.pstep.eq_2, ih1 h.1, ih2 h.2, Bridge.fromMaybe_eq,
      Bridge.subst_eq]
  | case3 t1 t2 hne _ _ ih1 ih2 | case4 t1 t2 hne _ ih1 ih2 =>
    intro h
    simp only [tyRedexesSafe, Bool.and_eq_true] at h
    rw [Sb_subst_typ_tabs_no_shift.pstep.eq_3 _ _ hne, Impl.pstep.eq_3 _ _ hne, ih1 h.1, ih2 h.2,
      Bridge.fromMaybe_eq]
    cases Impl.pstep t1 <;> cases Impl.pstep t2 <;> rfl
  | case5 ty t ih =>
    intro h
    rw [Sb_subst_typ_tabs_no_shift.pstep.eq_4, Impl.pstep.eq_4, ih h]
  | case6 a t ty ih =>
    intro h
    simp only [tyRedexesSafe, tyRedexSafe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      at h
    rw [Sb_subst_typ_tabs_no_shift.pstep.eq_5, Impl.pstep.eq_5, ih h.2, Bridge.fromMaybe_eq]
    rcases h.1 with hc | hn
    · rw [substTyp_eq_of_closed hc]
    · rw [substTyp_eq_of_noTAbs (noTAbs_fromMaybe hn (noTAbs_pstep t))]
  | case7 t ty hne ih =>
    intro h
    simp only [tyRedexesSafe, Bool.and_eq_true] at h
    rw [Sb_subst_typ_tabs_no_shift.pstep.eq_6 _ _ hne, Impl.pstep.eq_6 _ _ hne, ih h.2]
  | case8 t h1 h2 h3 h4 h5 h6 =>
    intro _
    rw [Sb_subst_typ_tabs_no_shift.pstep.eq_7 t h1 h2 h3 h4 h5 h6, Impl.pstep.eq_7 t h1 h2 h3 h4 h5 h6]

/-- **FS under `tyRedexesSafe`**: the whole pair (step, input type) agrees, for every input. -/
theorem fs_of_tyRedexesSafe (x : Input) (h : tyRedexesSafe x.t = true) :
    Sb_subst_typ_tabs_no_shift.pstep x.t = Sf.pstep x.t ∧
      Sb_subst_typ_tabs_no_shift.getTyp 40 .Empty x.t = Sf.getTyp 40 .Empty x.t :=
  ⟨pstep_eq_of_tyRedexesSafe x.t h, fs_checker x⟩

/-! ## b lies inside the complement of the condition -/

theorem freeRejected_typHasFree {fl : List Bool} {pos : Bool} {k : Nat} {ty : Typ}
    (h : freeRejected fl pos k ty = true) : typHasFree k ty = true := by
  induction ty generalizing pos k with
  | Top => simp [freeRejected] at h
  | TVar i => simp only [freeRejected, Bool.and_eq_true] at h; simpa [typHasFree] using h.1
  | Arr a b iha ihb =>
    simp only [freeRejected, Bool.or_eq_true] at h
    simp only [typHasFree, Bool.or_eq_true]
    exact h.imp iha ihb
  | All a b iha ihb =>
    simp only [freeRejected, Bool.or_eq_true] at h
    simp only [typHasFree, Bool.or_eq_true]
    exact h.imp iha ihb

theorem occRejected_typHasFree {fl : List Bool} {ty : Typ} {pos : Bool} {n : Nat} {A : Typ}
    (h : occRejected fl ty pos n A = true) : typHasFree 0 ty = true := by
  induction A generalizing pos n with
  | Top => simp [occRejected] at h
  | TVar i =>
    simp only [occRejected, Bool.and_eq_true] at h
    exact freeRejected_typHasFree h.2
  | Arr a b iha ihb =>
    simp only [occRejected, Bool.or_eq_true] at h
    exact h.elim iha ihb
  | All a b iha ihb =>
    simp only [occRejected, Bool.or_eq_true] at h
    exact h.elim iha ihb

theorem leafTAppRejected_typHasFree {tbs : List TBinder} {vbs : List VBinder} {ty : Typ}
    {n f : Nat} {arg : Typ} (h : leafTAppRejected tbs vbs ty n f arg = true) :
    typHasFree 0 ty = true := by
  unfold leafTAppRejected at h
  split at h
  · split at h
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · exact occRejected_typHasFree h
      · exact freeRejected_typHasFree h
    · simp at h
  · simp at h

/-- A body spine accepted by `bodyHit` has a `TAbs` above the rejected occurrence, and the type
argument has a free variable (`vbs`: every hit entry was made under a `TAbs`, with such a `ty`). -/
theorem bodyHit_facts (ty : Typ) : ∀ (s : Term) (tbs : List TBinder) (vbs : List VBinder)
    (deep : Bool) (n : Nat),
    (∀ (f : Nat) (e : VBinder), vbs[f]? = some e → e.2.1 = true → deep = true ∧ typHasFree 0 ty = true) →
    bodyHit ty tbs vbs deep n s = true →
    typHasFree 0 ty = true ∧ (deep = true ∨ noTAbs s = false)
  | Var i, tbs, vbs, deep, n, hv, hb => by
    simp only [bodyHit] at hb
    split at hb
    · rename_i e a hit tlen xAt he
      obtain ⟨h1, h2⟩ := hv i _ he hb
      exact ⟨h2, Or.inl h1⟩
    · simp at hb
  | Abs a b, tbs, vbs, deep, n, hv, hb => by
    simp only [bodyHit, Bool.or_eq_true, Bool.and_eq_true] at hb
    rcases hb with ⟨hd, ho⟩ | hb
    · exact ⟨occRejected_typHasFree ho, Or.inl hd⟩
    · have hv' : ∀ (f : Nat) (e : VBinder), ((a, deep && typMentions n a && typHasFree 0 ty, tbs.length, some n) ::
          vbs)[f]? = some e → e.2.1 = true → deep = true ∧ typHasFree 0 ty = true := by
        intro f e he hh
        cases f with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at he
          subst he
          simp only [Bool.and_eq_true] at hh
          exact ⟨hh.1.1, hh.2⟩
        | succ f => exact hv f e (by simpa using he) hh
      exact bodyHit_facts ty b tbs _ deep n hv' hb
  | TAbs a b, tbs, vbs, deep, n, hv, hb => by
    simp only [bodyHit, Bool.or_eq_true, Bool.and_eq_true] at hb
    rcases hb with ⟨hd, ho⟩ | hb
    · exact ⟨occRejected_typHasFree ho, Or.inl hd⟩
    · have hv' : ∀ (f : Nat) (e : VBinder), vbs[f]? = some e → e.2.1 = true → true = true ∧ typHasFree 0 ty = true :=
        fun f e he hh => ⟨rfl, (hv f e he hh).2⟩
      exact ⟨(bodyHit_facts ty b _ vbs true (n + 1) hv' hb).1, Or.inr rfl⟩
  | App _ _, _, _, _, _, _, hb => by simp [bodyHit] at hb
  | TApp (Var f) arg, tbs, vbs, deep, n, _, hb => by
    simp only [bodyHit, Bool.and_eq_true] at hb
    exact ⟨leafTAppRejected_typHasFree hb.2, Or.inl hb.1⟩
  | TApp (Abs _ _) _, _, _, _, _, _, hb => by simp [bodyHit] at hb
  | TApp (App _ _) _, _, _, _, _, _, hb => by simp [bodyHit] at hb
  | TApp (TAbs _ _) _, _, _, _, _, _, hb => by simp [bodyHit] at hb
  | TApp (TApp _ _) _, _, _, _, _, _, hb => by simp [bodyHit] at hb

theorem spineHit_not_safe : ∀ (t : Term) (tbs : List TBinder) (vbs : List VBinder),
    (∀ (f : Nat) (e : VBinder), vbs[f]? = some e → e.2.1 = false) → spineHit tbs vbs t = true →
    tyRedexesSafe t = false
  | Abs a b, tbs, vbs, hv, hs => by
    have hv' : ∀ (f : Nat) (e : VBinder), ((a, false, tbs.length, none) :: vbs)[f]? = some e → e.2.1 = false := by
      intro f e he
      cases f with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at he; subst he; rfl
      | succ f => exact hv f e (by simpa using he)
    simpa [tyRedexesSafe] using spineHit_not_safe b tbs _ hv' (by simpa [spineHit] using hs)
  | TAbs a b, tbs, vbs, hv, hs => by
    simpa [tyRedexesSafe] using spineHit_not_safe b _ vbs hv (by simpa [spineHit] using hs)
  | TApp (TAbs B body) ty, tbs, vbs, hv, hs => by
    have hv' : ∀ (f : Nat) (e : VBinder), vbs[f]? = some e → e.2.1 = true → false = true ∧ typHasFree 0 ty = true :=
      fun f e he hh => by rw [hv f e he] at hh; cases hh
    obtain ⟨hf, hd⟩ := bodyHit_facts ty body tbs vbs false 0 hv' (by simpa [spineHit] using hs)
    simp only [Bool.false_eq_true, false_or] at hd
    simp [tyRedexesSafe, tyRedexSafe, hf, hd]
  | Var _, _, _, _, hs => by simp [spineHit] at hs
  | App _ _, _, _, _, hs => by simp [spineHit] at hs
  | TApp (Var _) _, _, _, _, hs => by simp [spineHit] at hs
  | TApp (Abs _ _) _, _, _, _, hs => by simp [spineHit] at hs
  | TApp (App _ _) _, _, _, _, hs => by simp [spineHit] at hs
  | TApp (TApp _ _) _, _, _, _, hs => by simp [spineHit] at hs

/-- b ⊆ ¬`tyRedexesSafe`: a member's outer redex has an open argument and a body with a `TAbs`. -/
theorem tyRedexesSafe_false_of_member (x : Input) (h : member x = true) :
    tyRedexesSafe x.t = false :=
  spineHit_not_safe x.t [] [] (fun _ _ he => by simp at he) h

end SystemF.Claims.subst_typ_tabs_no_shift.FS
