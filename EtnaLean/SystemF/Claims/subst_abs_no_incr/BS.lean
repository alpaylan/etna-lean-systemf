import EtnaLean.SystemF.Claims.subst_abs_no_incr.Basic
/-!
# SystemF/subst_abs_no_incr: bug soundness

Every valid member of b fails P on the buggy code.

The buggy `subst` keeps the index `0` under every `Abs` of a contracted redex body
(`Abs ty (subst t x (shift 0 s))`), so at a position of the body below `a` abstractions and `m`
type abstractions, `Var 0` becomes the argument `s` (the stepped argument, shifted once per binder
on the way), `Var (h + 1)` becomes `Var h`, and the reduct's environment `E` there is the input's
environment `e` without the redex binder (`Walk`). Hence the reduct's `Var h` has the type
`reboundTyp` gives (`reboundTyp_spec`), its promotion is the one `promoted` / `reboundHead` give
(`reboundPromoted_spec`, `reboundHead_spec`; for the argument, up to `tshift 0` once per type
abstraction, which keeps head constructors and closed types: `Lib` weakening and the determinism of
`Typed` / `Promote`), and `subCheck` in `E` is `subCheck` in `e` (`EnvEq`).

* (a) `illTypedRedex`: the redex and the misused application sit at positions that `pstep` keeps in
  place, so the reduct has the application `App (Var h)' u'` (or `TApp`), which the checker rejects
  (`appMisuse_bs`, `tappMisuse_bs`), and `getTyp` is strict (`headMisuse_bs`, `illTypedRedex_bs`).
* (b) `spineChainRedex`: the input's type and the reduct's type have the same `Arr` / `All` prefix
  (the spine and the chain), so `subCheck` descends to the leaf (`chainMisbinds_bs`,
  `spineChainRedex_bs`), where b says the check is false at fuel `1000`, hence at the smaller fuel
  reached (`subCheck_mono`).
-/

namespace SystemF.Claims.subst_abs_no_incr.BS
open SystemF Typ Term Env SystemF.Impl SystemF.Lib SystemF.Claims.subst_abs_no_incr
open SystemF.Claims.subst_abs_no_incr.Basic
open SystemF.Sb_subst_abs_no_incr renaming pstep → sbPstep, subst → sbSubst

/-! ## The position inside the redex body -/

/-- Inside the body of the redex `App (Abs T body) arg` (redex environment `eR`, stepped argument
`s0`), at a position below `a` abstractions and `m` type abstractions: `e` is the input's
environment (with `T`), `E` the reduct's (without `T`), and `s` what the buggy `subst` puts for
`Var 0` there. -/
inductive Walk (eR : Env) (T : Typ) (s0 : Term) : Nat → Nat → Env → Env → Term → Prop where
  | start : Walk eR T s0 0 0 (EVar eR T) eR s0
  | abs {a m : Nat} {e E : Env} {s : Term} (U : Typ) :
      Walk eR T s0 a m e E s → Walk eR T s0 (a + 1) m (EVar e U) (EVar E U) (shift 0 s)
  | tabs {a m : Nat} {e E : Env} {s : Term} (U : Typ) :
      Walk eR T s0 a m e E s → Walk eR T s0 a (m + 1) (EBound e U) (EBound E U) (shiftTyp 0 s)

theorem Walk.insV {eR : Env} {T : Typ} {s0 : Term} {a m : Nat} {e E : Env} {s : Term}
    (hw : Walk eR T s0 a m e E s) (he : wfEnv e = true) : InsV a E e := by
  induction hw with
  | start =>
    simp only [wfEnv_evar, Bool.and_eq_true] at he
    exact InsV.here he.1
  | abs U _ ih =>
    simp only [wfEnv_evar, Bool.and_eq_true] at he
    exact InsV.var U (ih he.2)
  | tabs U _ ih =>
    simp only [wfEnv_ebound, Bool.and_eq_true] at he
    exact InsV.bound U (ih he.2)

/-- Weakening along the walk: the argument's typing and promotions in `eR` carry over to `s` in `E`,
shifted once per type abstraction. -/
theorem Walk.weaken {eR : Env} {T : Typ} {s0 : Term} {a m : Nat} {e E : Env} {s : Term}
    (hw : Walk eR T s0 a m e E s) (hE : wfEnv E = true) :
    (∀ A, Typed eR s0 A → Typed E s (tshN m A)) ∧
      (∀ A H, Promote eR A H → Promote E (tshN m A) (tshN m H)) := by
  induction hw with
  | start => exact ⟨fun _ h => h, fun _ _ h => h⟩
  | abs U _ ih =>
    simp only [wfEnv_evar, Bool.and_eq_true] at hE
    obtain ⟨ih1, ih2⟩ := ih hE.2
    exact ⟨fun A h => (ih1 A h).weakenV (InsV.here hE.1),
      fun A H h => (ih2 A H h).weakenV (InsV.here hE.1)⟩
  | tabs U _ ih =>
    simp only [wfEnv_ebound, Bool.and_eq_true] at hE
    obtain ⟨ih1, ih2⟩ := ih hE.2
    exact ⟨fun A h => (ih1 A h).weakenB (InsB.here hE.1),
      fun A H h => (ih2 A H h).weakenB (InsB.here hE.1)⟩

/-! ## What a variable of the body stands for in the reduct -/

section Rebound
variable {eR : Env} {T : Typ} {arg : Term} {a m : Nat} {e E : Env} {s : Term}

/-- The argument's type, when `argTyp` gives it, is the type of `s`. -/
theorem argTyp_spec (hw : Walk eR T (fm arg) a m e E s) {B A' : Typ}
    (hB : argTyp eR arg m = some B) (hA' : getTyp 1000 E s = some A') : A' = B := by
  unfold argTyp at hB
  rw [Bridge.getTyp_eq] at hB
  split at hB
  · rename_i hrf
    cases hA : getTyp 40 eR arg with
    | none => simp [hA] at hB
    | some A =>
      simp only [hA, Option.bind_some] at hB
      split at hB
      · rename_i hc
        simp only [Option.some.injEq] at hB
        subst hB
        rw [fm_of_redexFree hrf] at hw
        have hT' := typed_of_getTyp hA'
        have h1 := typed_det hT' ((hw.weaken hT'.wf.1).1 A (typed_of_getTyp hA))
        rw [h1]
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
        rcases hc with hc | hc
        · subst hc; rfl
        · exact tshN_closed hc m
      · simp at hB
  · simp at hB

/-- The argument's promotion carries over to `s`, shifted. -/
theorem argPromote_spec (hw : Walk eR T (fm arg) a m e E s) (hrf : redexFree arg = true)
    {A H A' X : Typ} (hA : getTyp 40 eR arg = some A) (hH : promoteTVar 1000 eR A = some H)
    (hA' : getTyp 1000 E s = some A') (hX : promoteTVar 1000 E A' = some X) : X = tshN m H := by
  rw [fm_of_redexFree hrf] at hw
  have hT' := typed_of_getTyp hA'
  have hwk := hw.weaken hT'.wf.1
  have h1 := typed_det hT' (hwk.1 A (typed_of_getTyp hA))
  subst h1
  exact promote_det (promote_of_promoteTVar hX) (hwk.2 A H (promote_of_promoteTVar hH))

theorem reboundVar_spec (hw : Walk eR T (fm arg) a m e E s) (he : wfEnv e = true) (h : Nat) :
    reboundTyp e eR arg a m (h + 1) = getVar E h := by
  have hi := hw.insV he
  simp only [reboundTyp, Bridge.getVar_eq]
  split
  · exact hi.getVar_lt (by omega)
  · exact hi.getVar_ge (by omega)

theorem reboundTyp_spec (hw : Walk eR T (fm arg) a m e E s) (he : wfEnv e = true) {h : Nat}
    {B B' : Typ} (hB : reboundTyp e eR arg a m h = some B)
    (hB' : getTyp 1000 E (sbSubst (Var h) 0 s) = some B') : B' = B := by
  cases h with
  | zero => exact argTyp_spec hw hB hB'
  | succ h =>
    rw [reboundVar_spec hw he] at hB
    rw [sbSubst_var_succ] at hB'
    have := (getTyp_var_inv hB').2
    rw [hB] at this; cases this; rfl

theorem reboundPromoted_spec (hw : Walk eR T (fm arg) a m e E s) {h : Nat} {P A' X : Typ}
    (hP : promoted e (reboundTyp e eR arg a m h) = some P)
    (hA' : getTyp 1000 E (sbSubst (Var h) 0 s) = some A')
    (hX : promoteTVar 1000 E A' = some X) : X = P ∧ wfEnv e = true := by
  unfold promoted at hP
  rw [Bridge.promoteTVar_eq] at hP
  cases hR : reboundTyp e eR arg a m h with
  | none => simp [hR] at hP
  | some R =>
    simp only [hR, Option.bind_some] at hP
    have he := promoteTVar_wf hP
    have h1 := reboundTyp_spec hw he hR hA'
    subst h1
    rw [promoteTVar_envEq 1000 (envEq_of_insV (hw.insV he) he)] at hP
    rw [hP] at hX; cases hX
    exact ⟨rfl, he⟩

theorem reboundHead_spec (hw : Walk eR T (fm arg) a m e E s) {h : Nat} {H A' X : Typ}
    (hH : reboundHead e eR arg a m h = some H)
    (hA' : getTyp 1000 E (sbSubst (Var h) 0 s) = some A')
    (hX : promoteTVar 1000 E A' = some X) : ∃ k, X = tshN k H := by
  cases h with
  | zero =>
    simp only [reboundHead] at hH
    split at hH
    · rename_i hrf
      unfold promoted at hH
      rw [Bridge.getTyp_eq, Bridge.promoteTVar_eq] at hH
      cases hA : getTyp 40 eR arg with
      | none => simp [hA] at hH
      | some A =>
        simp only [hA, Option.bind_some] at hH
        exact ⟨m, argPromote_spec hw hrf hA hH hA' hX⟩
    · simp at hH
  | succ h =>
    simp only [reboundHead] at hH
    exact ⟨0, (reboundPromoted_spec hw hH hA' hX).1⟩

end Rebound

/-! ## (a) An ill-typed application in the reduct -/

section Misuse
variable {eR : Env} {T : Typ} {arg : Term} {a m : Nat} {e E : Env} {s : Term}

theorem appMisuse_bs (hw : Walk eR T (fm arg) a m e E s) {h : Nat} {u : Term}
    (hm : (match reboundHead e eR arg a m h with
      | some (Arr _ _) =>
        match promoted e (reboundTyp e eR arg a m h), u with
        | some (Arr dom _), Var h2 =>
          match reboundTyp e eR arg a m h2 with
          | some B => !Sb_subst_abs_no_incr.subCheck 1000 e B dom
          | none => false
        | _, _ => false
      | some _ => true
      | none => false) = true) :
    getTyp 1000 E (App (sbSubst (Var h) 0 s) (sbSubst (fm u) 0 s)) = none := by
  cases hX : getTyp 1000 E (App (sbSubst (Var h) 0 s) (sbSubst (fm u) 0 s)) with
  | none => rfl
  | some X =>
    exfalso
    obtain ⟨A', d, B', hA', hp, hB', hs⟩ := getTyp_app_inv hX
    have notArr : ∀ H, reboundHead e eR arg a m h = some H → (∀ d0 c0, H ≠ Arr d0 c0) → False := by
      intro H hH hna
      obtain ⟨k, hk⟩ := reboundHead_spec hw hH hA' hp
      obtain ⟨d0, c0, hH0, -⟩ := tshN_eq_arr k hk.symm
      exact hna d0 c0 hH0
    cases hH : reboundHead e eR arg a m h with
    | none => simp [hH] at hm
    | some H =>
      cases H with
      | Arr d0 c0 =>
        simp only [hH] at hm
        cases hP : promoted e (reboundTyp e eR arg a m h) with
        | none => simp [hP] at hm
        | some P =>
          cases P with
          | Arr dom r =>
            cases u with
            | Var h2 =>
              simp only [hP] at hm
              cases hB : reboundTyp e eR arg a m h2 with
              | none => simp [hB] at hm
              | some B =>
                simp only [hB, Bridge.subCheck_eq, Bool.not_eq_true'] at hm
                obtain ⟨hXP, he⟩ := reboundPromoted_spec hw hP hA' hp
                cases hXP
                rw [fm_var] at hB'
                have h1 := reboundTyp_spec hw he hB hB'
                subst h1
                rw [← subCheck_envEq 1000 (envEq_of_insV (hw.insV he) he), hm] at hs
                cases hs
            | _ => simp [hP] at hm
          | _ => simp [hP] at hm
      | Top => exact notArr _ hH (fun _ _ h => by cases h)
      | TVar _ => exact notArr _ hH (fun _ _ h => by cases h)
      | All _ _ => exact notArr _ hH (fun _ _ h => by cases h)

theorem tappMisuse_bs (hw : Walk eR T (fm arg) a m e E s) {h : Nat} {ty : Typ}
    (hm : (match reboundHead e eR arg a m h with
      | some (All _ _) =>
        match promoted e (reboundTyp e eR arg a m h) with
        | some (All bound _) => !Sb_subst_abs_no_incr.subCheck 1000 e ty bound
        | _ => false
      | some _ => true
      | none => false) = true) :
    getTyp 1000 E (TApp (sbSubst (Var h) 0 s) ty) = none := by
  cases hX : getTyp 1000 E (TApp (sbSubst (Var h) 0 s) ty) with
  | none => rfl
  | some X =>
    exfalso
    obtain ⟨A', b, c, hA', hp, hs, -⟩ := getTyp_tapp_inv hX
    have notAll : ∀ H, reboundHead e eR arg a m h = some H → (∀ b0 c0, H ≠ All b0 c0) → False := by
      intro H hH hna
      obtain ⟨k, hk⟩ := reboundHead_spec hw hH hA' hp
      obtain ⟨b0, c0, hH0, -⟩ := tshN_eq_all k hk.symm
      exact hna b0 c0 hH0
    cases hH : reboundHead e eR arg a m h with
    | none => simp [hH] at hm
    | some H =>
      cases H with
      | All b0 c0 =>
        simp only [hH] at hm
        cases hP : promoted e (reboundTyp e eR arg a m h) with
        | none => simp [hP] at hm
        | some P =>
          cases P with
          | All bound r =>
            simp only [hP, Bridge.subCheck_eq, Bool.not_eq_true'] at hm
            obtain ⟨hXP, he⟩ := reboundPromoted_spec hw hP hA' hp
            cases hXP
            rw [← subCheck_envEq 1000 (envEq_of_insV (hw.insV he) he), hm] at hs
            cases hs
          | _ => simp [hP] at hm
      | Top => exact notAll _ hH (fun _ _ h => by cases h)
      | TVar _ => exact notAll _ hH (fun _ _ h => by cases h)
      | Arr _ _ => exact notAll _ hH (fun _ _ h => by cases h)

theorem headMisuse_app {t1 : Term} (h1 : ∀ U b, t1 ≠ Abs U b) (h2 : ∀ x, t1 ≠ Var x) (t2 : Term) :
    headMisuse e eR arg a m (App t1 t2) =
      (headMisuse e eR arg a m t1 || headMisuse e eR arg a m t2) := by
  cases t1 with
  | Abs U b => exact absurd rfl (h1 U b)
  | Var x => exact absurd rfl (h2 x)
  | _ => rfl

theorem headMisuse_tapp {t : Term} (h1 : ∀ U b, t ≠ TAbs U b) (h2 : ∀ x, t ≠ Var x) (ty : Typ) :
    headMisuse e eR arg a m (TApp t ty) = headMisuse e eR arg a m t := by
  cases t with
  | TAbs U b => exact absurd rfl (h1 U b)
  | Var x => exact absurd rfl (h2 x)
  | _ => rfl

end Misuse

/-- Inside the redex body, at a position kept in place by `pstep`, a misuse makes the reduct there
ill-typed. -/
theorem headMisuse_bs {eR : Env} {T : Typ} {arg : Term} : ∀ (t : Term) {a m : Nat} {e E : Env}
    {s : Term}, Walk eR T (fm arg) a m e E s → headMisuse e eR arg a m t = true →
    getTyp 1000 E (sbSubst (fm t) 0 s) = none := by
  intro t
  induction t with
  | Var _ => intro a m e E s _ h; simp [headMisuse] at h
  | Abs U t ih =>
    intro a m e E s hw h
    simp only [headMisuse] at h
    rw [fm_abs, sbSubst_abs]
    exact getTyp_abs_none (ih (hw.abs U) h)
  | TAbs U t ih =>
    intro a m e E s hw h
    simp only [headMisuse] at h
    rw [fm_tabs, sbSubst_tabs]
    exact getTyp_tabs_none (ih (hw.tabs U) h)
  | App t1 t2 ih1 ih2 =>
    intro a m e E s hw h
    by_cases hA : ∃ U b, t1 = Abs U b
    · obtain ⟨U, b, rfl⟩ := hA; simp [headMisuse] at h
    have h1 : ∀ U b, t1 ≠ Abs U b := fun U b he => hA ⟨U, b, he⟩
    rw [fm_app h1, sbSubst_app]
    by_cases hV : ∃ x, t1 = Var x
    · obtain ⟨x, rfl⟩ := hV
      rw [fm_var]
      simp only [headMisuse, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | h
      · exact appMisuse_bs hw h.2
      · exact getTyp_app_none_right (ih2 hw h)
    · have h2 : ∀ x, t1 ≠ Var x := fun x he => hV ⟨x, he⟩
      rw [headMisuse_app h1 h2, Bool.or_eq_true] at h
      rcases h with h | h
      · exact getTyp_app_none_left (ih1 hw h)
      · exact getTyp_app_none_right (ih2 hw h)
  | TApp t ty ih =>
    intro a m e E s hw h
    by_cases hA : ∃ U b, t = TAbs U b
    · obtain ⟨U, b, rfl⟩ := hA; simp [headMisuse] at h
    have h1 : ∀ U b, t ≠ TAbs U b := fun U b he => hA ⟨U, b, he⟩
    rw [fm_tapp h1, sbSubst_tapp]
    by_cases hV : ∃ x, t = Var x
    · obtain ⟨x, rfl⟩ := hV
      rw [fm_var]
      simp only [headMisuse, Bool.and_eq_true] at h
      exact tappMisuse_bs hw h.2
    · have h2 : ∀ x, t ≠ Var x := fun x he => hV ⟨x, he⟩
      rw [headMisuse_tapp h1 h2] at h
      exact getTyp_tapp_none (ih hw h)

theorem illTypedRedex_app {e : Env} {t1 : Term} (h1 : ∀ U b, t1 ≠ Abs U b) (t2 : Term) :
    illTypedRedex e (App t1 t2) = (illTypedRedex e t1 || illTypedRedex e t2) := by
  cases t1 with
  | Abs U b => exact absurd rfl (h1 U b)
  | _ => rfl

theorem illTypedRedex_tapp {e : Env} {t : Term} (h1 : ∀ U b, t ≠ TAbs U b) (ty : Typ) :
    illTypedRedex e (TApp t ty) = illTypedRedex e t := by
  cases t with
  | TAbs U b => exact absurd rfl (h1 U b)
  | _ => rfl

/-- (a): the term has a redex (so it steps), and its reduct is ill-typed. -/
theorem illTypedRedex_bs : ∀ (t : Term) {e : Env}, illTypedRedex e t = true →
    getTyp 1000 e (fm t) = none ∧ redexFree t = false := by
  intro t
  induction t with
  | Var _ => intro e h; simp [illTypedRedex] at h
  | Abs U t ih =>
    intro e h
    simp only [illTypedRedex] at h
    rw [fm_abs]
    exact ⟨getTyp_abs_none (ih h).1, by simp only [redexFree, (ih h).2]⟩
  | TAbs U t ih =>
    intro e h
    simp only [illTypedRedex] at h
    rw [fm_tabs]
    exact ⟨getTyp_tabs_none (ih h).1, by simp only [redexFree, (ih h).2]⟩
  | App t1 t2 ih1 ih2 =>
    intro e h
    by_cases hA : ∃ U b, t1 = Abs U b
    · obtain ⟨U, b, rfl⟩ := hA
      simp only [illTypedRedex] at h
      rw [fm_redex]
      exact ⟨headMisuse_bs b Walk.start h, rfl⟩
    · have h1 : ∀ U b, t1 ≠ Abs U b := fun U b he => hA ⟨U, b, he⟩
      rw [illTypedRedex_app h1, Bool.or_eq_true] at h
      rw [fm_app h1, redexFree_app h1]
      rcases h with h | h
      · exact ⟨getTyp_app_none_left (ih1 h).1, by simp only [(ih1 h).2, Bool.false_and]⟩
      · exact ⟨getTyp_app_none_right (ih2 h).1, by simp only [(ih2 h).2, Bool.and_false]⟩
  | TApp t ty ih =>
    intro e h
    by_cases hA : ∃ U b, t = TAbs U b
    · obtain ⟨U, b, rfl⟩ := hA; simp [illTypedRedex] at h
    · have h1 : ∀ U b, t ≠ TAbs U b := fun U b he => hA ⟨U, b, he⟩
      rw [illTypedRedex_tapp h1] at h
      rw [fm_tapp h1, redexFree_tapp h1]
      exact ⟨getTyp_tapp_none (ih h).1, (ih h).2⟩

/-! ## (b) A wrong type at the leaf of the chain -/

theorem leafMisbinds_inv {te : Env} {want got : Option Typ} {mb : Bool}
    (h : leafMisbinds te want mb got = true) :
    ∃ g w, got = some g ∧ want = some w ∧ subCheck 1000 te g w = false := by
  unfold leafMisbinds at h
  cases got with
  | none => simp at h
  | some g =>
    cases want with
    | none => simp at h
    | some w =>
      simp only [Bridge.subCheck_eq, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨g, w, rfl, rfl, h.2⟩

section Chain
variable {eR : Env} {T : Typ} {arg : Term} {a m : Nat} {e E : Env} {s : Term}

/-- The result type of the reduct's application leaf is the one `reboundAppResult` gives. -/
theorem appResult_spec (hw : Walk eR T (fm arg) a m e E s) {h : Nat} {g A' d X : Typ}
    (hg : reboundAppResult e eR arg a m h = some g)
    (hA' : getTyp 1000 E (sbSubst (Var h) 0 s) = some A')
    (hp : promoteTVar 1000 E A' = some (Arr d X)) : X = g := by
  have second : (match reboundHead e eR arg a m h with
      | some (Arr _ r) => if typClosedBelow 0 r = true then some r else none
      | _ => none) = some g → X = g := by
    intro hg
    cases hH : reboundHead e eR arg a m h with
    | none => simp [hH] at hg
    | some H =>
      cases H with
      | Arr d0 r =>
        simp only [hH] at hg
        split at hg
        · rename_i hcl
          simp only [Option.some.injEq] at hg
          subst hg
          obtain ⟨k, hk⟩ := reboundHead_spec hw hH hA' hp
          obtain ⟨d1, c1, hH1, hc⟩ := tshN_eq_arr k hk.symm
          cases hH1
          rw [hc, tshN_closed hcl]
        · simp at hg
      | _ => simp [hH] at hg
  unfold reboundAppResult at hg
  cases hP : promoted e (reboundTyp e eR arg a m h) with
  | none => simp only [hP] at hg; exact second hg
  | some P =>
    cases P with
    | Arr d0 r =>
      simp only [hP, Option.some.injEq] at hg
      subst hg
      have := (reboundPromoted_spec hw hP hA' hp).1
      cases this; rfl
    | _ => simp only [hP] at hg; exact second hg

/-- The result type of the reduct's type-application leaf is the one `reboundTAppResult` gives. -/
theorem tappResult_spec (hw : Walk eR T (fm arg) a m e E s) {h : Nat} {g A' b c : Typ} (ty : Typ)
    (hg : reboundTAppResult e eR arg a m h = some g)
    (hA' : getTyp 1000 E (sbSubst (Var h) 0 s) = some A')
    (hp : promoteTVar 1000 E A' = some (All b c)) : tsubst c 0 ty = g := by
  unfold reboundTAppResult at hg
  cases hH : reboundHead e eR arg a m h with
  | none => simp [hH] at hg
  | some H =>
    cases H with
    | All b0 r =>
      simp only [hH] at hg
      split at hg
      · rename_i hcl
        simp only [Option.some.injEq] at hg
        subst hg
        obtain ⟨k, hk⟩ := reboundHead_spec hw hH hA' hp
        obtain ⟨b1, c1, hH1, hc⟩ := tshN_eq_all k hk.symm
        cases hH1
        rw [hc hcl, tsubst_closed r 0 0 ty hcl (Nat.le_refl 0)]
      · simp at hg
    | _ => simp [hH] at hg

end Chain

/-- Down the chain: the reduct's type is never a subtype of the input's (fuel `≤ 1000`, in the
type-binder environment `te`). -/
theorem chainMisbinds_bs {eR : Env} {T : Typ} {arg : Term} : ∀ (body : Term) {a m : Nat}
    {e te E : Env} {s : Term} {Tb Tb' : Typ}, Walk eR T (fm arg) a m e E s →
    chainMisbinds e te eR arg a m body = true → getTyp 40 e body = some Tb →
    getTyp 1000 E (sbSubst (fm body) 0 s) = some Tb' →
    ∀ n, n ≤ 1000 → subCheck n te Tb' Tb = false := by
  intro body
  induction body with
  | Abs U t ih =>
    intro a m e te E s Tb Tb' hw hc hTb hTb' n hn
    simp only [chainMisbinds] at hc
    obtain ⟨T2, hT2, rfl⟩ := getTyp_abs_inv hTb
    rw [fm_abs, sbSubst_abs] at hTb'
    obtain ⟨T2', hT2', rfl⟩ := getTyp_abs_inv hTb'
    exact subCheck_arr_false (fun k hk => ih (hw.abs U) hc hT2 hT2' k (by omega))
  | TAbs U t ih =>
    intro a m e te E s Tb Tb' hw hc hTb hTb' n hn
    simp only [chainMisbinds] at hc
    obtain ⟨T2, hT2, rfl⟩ := getTyp_tabs_inv hTb
    rw [fm_tabs, sbSubst_tabs] at hTb'
    obtain ⟨T2', hT2', rfl⟩ := getTyp_tabs_inv hTb'
    exact subCheck_all_false (fun k hk => ih (hw.tabs U) hc hT2 hT2' k (by omega))
  | Var h =>
    intro a m e te E s Tb Tb' hw hc hTb hTb' n hn
    simp only [chainMisbinds, Bridge.getTyp_eq] at hc
    obtain ⟨g, w, hg, hw', hgw⟩ := leafMisbinds_inv hc
    rw [hTb] at hw'; cases hw'
    rw [fm_var] at hTb'
    rw [reboundTyp_spec hw (getTyp_var_inv hTb).1 hg hTb']
    exact subCheck_false_le hn hgw
  | App t1 u _ _ =>
    intro a m e te E s Tb Tb' hw hc hTb hTb' n hn
    cases t1 with
    | Var h =>
      simp only [chainMisbinds, Bridge.getTyp_eq] at hc
      obtain ⟨g, w, hg, hw', hgw⟩ := leafMisbinds_inv hc
      rw [hTb] at hw'; cases hw'
      rw [fm_app (fun _ _ h => by cases h), fm_var, sbSubst_app] at hTb'
      obtain ⟨A', d, -, hA', hp, -, -⟩ := getTyp_app_inv hTb'
      rw [appResult_spec hw hg hA' hp]
      exact subCheck_false_le hn hgw
    | _ => simp [chainMisbinds] at hc
  | TApp t1 ty _ =>
    intro a m e te E s Tb Tb' hw hc hTb hTb' n hn
    cases t1 with
    | Var h =>
      simp only [chainMisbinds, Bridge.getTyp_eq] at hc
      obtain ⟨g, w, hg, hw', hgw⟩ := leafMisbinds_inv hc
      rw [hTb] at hw'; cases hw'
      rw [fm_tapp (fun _ _ h => by cases h), fm_var, sbSubst_tapp] at hTb'
      obtain ⟨A', b, c, hA', hp, -, rfl⟩ := getTyp_tapp_inv hTb'
      rw [tappResult_spec hw ty hg hA' hp]
      exact subCheck_false_le hn hgw
    | _ => simp [chainMisbinds] at hc

/-- (b): through the spine; the term has a redex (so it steps), and the reduct's type is never a
subtype of the input's. -/
theorem spineChainRedex_bs : ∀ (t : Term) {e te : Env}, spineChainRedex e te t = true →
    redexFree t = false ∧ ∀ {ty ty' : Typ}, getTyp 40 e t = some ty →
      getTyp 1000 e (fm t) = some ty' → ∀ n, n ≤ 1000 → subCheck n te ty' ty = false := by
  intro t
  induction t with
  | Abs U t ih =>
    intro e te h
    simp only [spineChainRedex] at h
    refine ⟨by simp only [redexFree, (ih h).1], fun hT hT' n hn => ?_⟩
    obtain ⟨T2, hT2, rfl⟩ := getTyp_abs_inv hT
    rw [fm_abs] at hT'
    obtain ⟨T2', hT2', rfl⟩ := getTyp_abs_inv hT'
    exact subCheck_arr_false (fun k hk => (ih h).2 hT2 hT2' k (by omega))
  | TAbs U t ih =>
    intro e te h
    simp only [spineChainRedex] at h
    refine ⟨by simp only [redexFree, (ih h).1], fun hT hT' n hn => ?_⟩
    obtain ⟨T2, hT2, rfl⟩ := getTyp_tabs_inv hT
    rw [fm_tabs] at hT'
    obtain ⟨T2', hT2', rfl⟩ := getTyp_tabs_inv hT'
    exact subCheck_all_false (fun k hk => (ih (te := EBound te U) h).2 hT2 hT2' k (by omega))
  | App t1 arg _ _ =>
    intro e te h
    cases t1 with
    | Abs U body =>
      simp only [spineChainRedex] at h
      refine ⟨rfl, fun hT hT' n hn => ?_⟩
      rw [fm_redex] at hT'
      exact chainMisbinds_bs body Walk.start h (getTyp_redex hT) hT' n hn
    | _ => simp [spineChainRedex] at h
  | Var _ => intro e te h; simp [spineChainRedex] at h
  | TApp _ _ _ => intro e te h; simp [spineChainRedex] at h

/-- **BS**: on every valid member of b, P fails on the buggy code. -/
theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro x hv hm hp
  unfold Valid at hv
  rw [Bridge.getTyp_eq] at hv
  cases hty : getTyp 40 .Empty x.t with
  | none => simp [hty] at hv
  | some ty =>
    have key : redexFree x.t = false ∧ typeCheck .Empty (fm x.t) ty = false := by
      unfold member at hm
      rw [Bool.or_eq_true] at hm
      rcases hm with h | h
      · obtain ⟨hn, hrf⟩ := illTypedRedex_bs x.t h
        exact ⟨hrf, by simp only [typeCheck, hn]⟩
      · obtain ⟨hrf, hsub⟩ := spineChainRedex_bs x.t h
        refine ⟨hrf, ?_⟩
        simp only [typeCheck]
        cases hR : getTyp 1000 .Empty (fm x.t) with
        | none => rfl
        | some R => exact hsub hty hR 1000 (Nat.le_refl _)
    apply hp
    simp only [SpecSb_subst_abs_no_incr.prop_SinglePreserve, Bridge.getTyp_eq, hty,
      pstep_of_not_redexFree key.1, SpecLibSb_subst_abs_no_incr.mtypeCheck, Bridge.typeCheck_eq,
      key.2]

end SystemF.Claims.subst_abs_no_incr.BS
