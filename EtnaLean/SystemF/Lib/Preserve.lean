import EtnaLean.SystemF.Lib.Subst
import EtnaLean.SystemF.Spec
/-!
# System F: preservation, and the properties modulo fuel

`Typed.preserve_pstep`: a parallel step `pstep` of a term typed at `T` (fuel-free `Typed`) gives a term
typed at a subtype of `T`; `Typed.preserve_multistep` the same for `multistep k pstep`. Connected to the
fuelled checker through soundness (`typed_of_getTyp`) and completeness (`getTyp_of_typed`,
`subCheck_of_sub`): `typeCheckN n` (the `typeCheck` of `Impl` with fuel `n` instead of `1000`)
accepts the reduct at the input's type for every large enough `n`
(`pstep_preserves_mod_fuel`, `multistep_preserves_mod_fuel`). So when `prop_SinglePreserve` or
`prop_MultiPreserve` is `some false`, the reduct's check fails only for lack of fuel: it succeeds at
every fuel from some `N > 1000` on (`prop_SinglePreserve_false_fuel`,
`prop_MultiPreserve_false_fuel`).
-/

namespace SystemF.Lib
open SystemF Typ Term Env SystemF.Impl SystemF.Spec SystemF.SpecLib

/-! ## Inversion -/

theorem Typed.abs_inv {e : Env} {T1 : Typ} {b : Term} {T : Typ} (h : Typed e (Abs T1 b) T) :
    ∃ T2, T = Arr T1 T2 ∧ Typed (EVar e T1) b T2 := by
  cases h with
  | abs hb => exact ⟨_, rfl, hb⟩

theorem Typed.tabs_inv {e : Env} {T1 : Typ} {b : Term} {T : Typ} (h : Typed e (TAbs T1 b) T) :
    ∃ T2, T = All T1 T2 ∧ Typed (EBound e T1) b T2 := by
  cases h with
  | tabs hb => exact ⟨_, rfl, hb⟩

theorem Sub.arr_arr_inv {e : Env} {S1 S2 T1 T2 : Typ} (h : Sub e (Arr S1 S2) (Arr T1 T2)) :
    Sub e T1 S1 ∧ Sub e S2 T2 := by
  cases h with
  | arr h1 h2 => exact ⟨h1, h2⟩

theorem Sub.all_all_inv {e : Env} {S1 S2 T1 T2 : Typ} (h : Sub e (All S1 S2) (All T1 T2)) :
    Sub e T1 S1 ∧ Sub (EBound e T1) S2 T2 := by
  cases h with
  | all h1 h2 => exact ⟨h1, h2⟩

theorem Promote.arr_eq {e : Env} {A B R : Typ} (h : Promote e (Arr A B) R) : R = Arr A B := by
  cases h with
  | other => rfl

theorem Promote.all_eq {e : Env} {A B R : Typ} (h : Promote e (All A B) R) : R = All A B := by
  cases h with
  | other => rfl

/-! ## Equation lemmas for `pstep` -/

@[simp] theorem fromMaybe_none {α : Type} (a : α) : fromMaybe a none = a := rfl

@[simp] theorem fromMaybe_some {α : Type} (a v : α) : fromMaybe a (some v) = v := rfl

theorem pstep_abs_some {T : Typ} {t t' : Term} (h : pstep (Abs T t) = some t') :
    ∃ b, pstep t = some b ∧ t' = Abs T b := by
  rw [pstep.eq_1] at h
  cases hb : pstep t with
  | none => rw [hb] at h; simp at h
  | some b => rw [hb] at h; simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
              exact ⟨b, rfl, h.symm⟩

theorem pstep_tabs_some {T : Typ} {t t' : Term} (h : pstep (TAbs T t) = some t') :
    ∃ b, pstep t = some b ∧ t' = TAbs T b := by
  rw [pstep.eq_4] at h
  cases hb : pstep t with
  | none => rw [hb] at h; simp at h
  | some b => rw [hb] at h; simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
              exact ⟨b, rfl, h.symm⟩

theorem pstep_app_some {t1 t2 t' : Term} (h1 : ∀ a b, t1 ≠ Abs a b) (h : pstep (App t1 t2) = some t') :
    t' = App (fromMaybe t1 (pstep t1)) (fromMaybe t2 (pstep t2)) := by
  rw [pstep.eq_3 _ _ (fun a b hab => h1 a b hab)] at h
  cases ha : pstep t1 <;> cases hb : pstep t2 <;> simp_all

theorem pstep_tapp_some {t t' : Term} {T : Typ} (h1 : ∀ a b, t ≠ TAbs a b)
    (h : pstep (TApp t T) = some t') : ∃ b, pstep t = some b ∧ t' = TApp b T := by
  rw [pstep.eq_6 _ _ (fun a b hab => h1 a b hab)] at h
  cases hb : pstep t with
  | none => rw [hb] at h; simp at h
  | some b => rw [hb] at h; simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
              exact ⟨b, rfl, h.symm⟩

/-! ## Preservation -/

/-- Every reduct of `t` is typed at a subtype of `T`. -/
def StepOK (e : Env) (t : Term) (T : Typ) : Prop :=
  ∀ t', pstep t = some t' → ∃ T', Typed e t' T' ∧ Sub e T' T

theorem fromMaybe_ok {e : Env} {t : Term} {T : Typ} (ht : Typed e t T) (h : StepOK e t T) :
    ∃ T', Typed e (fromMaybe t (pstep t)) T' ∧ Sub e T' T := by
  cases hp : pstep t with
  | none => exact ⟨T, ht, Sub.reflex ht.wf.1 ht.wf.2⟩
  | some t' => exact h t' hp

/-- The body of a reducing abstraction: from the abstraction's `StepOK`. -/
theorem fromMaybe_abs_body {e : Env} {T1 T2 : Typ} {b : Term} (hb : Typed (EVar e T1) b T2)
    (h : StepOK e (Abs T1 b) (Arr T1 T2)) :
    ∃ R, Typed (EVar e T1) (fromMaybe b (pstep b)) R ∧ Sub e R T2 := by
  cases hp : pstep b with
  | none =>
    have hwf := hb.wf
    simp only [wfEnv_evar, Bool.and_eq_true, wfTyp_evar] at hwf
    exact ⟨T2, hb, Sub.reflex hwf.1.2 hwf.2⟩
  | some b' =>
    have hstep : pstep (Abs T1 b) = some (Abs T1 b') := by rw [pstep.eq_1, hp]; rfl
    obtain ⟨X, hX, hs⟩ := h _ hstep
    obtain ⟨R, rfl, hR⟩ := hX.abs_inv
    exact ⟨R, hR, hs.arr_arr_inv.2⟩

/-- The body of a reducing type abstraction: from the type abstraction's `StepOK`. -/
theorem fromMaybe_tabs_body {e : Env} {T1 T2 : Typ} {b : Term} (hb : Typed (EBound e T1) b T2)
    (h : StepOK e (TAbs T1 b) (All T1 T2)) :
    ∃ R, Typed (EBound e T1) (fromMaybe b (pstep b)) R ∧ Sub (EBound e T1) R T2 := by
  cases hp : pstep b with
  | none =>
    have hwf := hb.wf
    exact ⟨T2, hb, Sub.reflex hwf.1 hwf.2⟩
  | some b' =>
    have hstep : pstep (TAbs T1 b) = some (TAbs T1 b') := by rw [pstep.eq_4, hp]; rfl
    obtain ⟨X, hX, hs⟩ := h _ hstep
    obtain ⟨R, rfl, hR⟩ := hX.tabs_inv
    exact ⟨R, hR, hs.all_all_inv.2⟩

theorem Typed.preserve_pstep {e : Env} {t : Term} {T : Typ} (h : Typed e t T) : StepOK e t T := by
  induction h with
  | var =>
    intro t' hp
    simp [Impl.pstep] at hp
  | @abs e T1 T2 b hb ih =>
    intro t' hp
    obtain ⟨b', hb', rfl⟩ := pstep_abs_some hp
    obtain ⟨R, hR, hs⟩ := ih b' hb'
    have hwf := hb.wf.1
    simp only [wfEnv_evar, Bool.and_eq_true] at hwf
    exact ⟨Arr T1 R, Typed.abs hR, Sub.arr (Sub.reflex hwf.2 hwf.1) (hs.strengthen0 hwf.1)⟩
  | @app e t1 t2 T1 T11 T12 T2 h1 hp h2 hs ih1 ih2 =>
    intro t' hst
    by_cases habs : ∃ a b, t1 = Abs a b
    · obtain ⟨a, b, rfl⟩ := habs
      rw [pstep.eq_2] at hst
      cases hst
      obtain ⟨Bt, rfl, hb⟩ := h1.abs_inv
      cases hp.arr_eq
      obtain ⟨R, hR, hRs⟩ := fromMaybe_abs_body hb ih1
      obtain ⟨S, hS, hSs⟩ := fromMaybe_ok h2 ih2
      obtain ⟨R', hR', hR's⟩ := hR.subst0 hS (hSs.trans hs)
      exact ⟨R', hR', hR's.trans hRs⟩
    · have hne : ∀ a b, t1 ≠ Abs a b := fun a b hab => habs ⟨a, b, hab⟩
      rw [pstep_app_some hne hst]
      obtain ⟨A, hA, hAs⟩ := fromMaybe_ok h1 ih1
      obtain ⟨B, hB, hBs⟩ := fromMaybe_ok h2 ih2
      exact Typed.app_sub hA (hAs.trans hp.sub) hB (hBs.trans hs)
  | @tabs e T1 T2 b hb ih =>
    intro t' hp
    obtain ⟨b', hb', rfl⟩ := pstep_tabs_some hp
    obtain ⟨R, hR, hs⟩ := ih b' hb'
    have hwf := hb.wf.1
    simp only [wfEnv_ebound, Bool.and_eq_true] at hwf
    exact ⟨All T1 R, Typed.tabs hR, Sub.all (Sub.reflex hwf.2 hwf.1) hs⟩
  | @tapp e t1 T1 T11 T12 T2 h1 hp hs ih =>
    intro t' hst
    by_cases habs : ∃ a b, t1 = TAbs a b
    · obtain ⟨a, b, rfl⟩ := habs
      rw [pstep.eq_5] at hst
      cases hst
      obtain ⟨Bt, rfl, hb⟩ := h1.tabs_inv
      cases hp.all_eq
      obtain ⟨R, hR, hRs⟩ := fromMaybe_tabs_body hb ih
      obtain ⟨R', hR', hR's⟩ := hR.substB0 hs
      exact ⟨R', hR', hR's.trans (hRs.subst0 hs)⟩
    · have hne : ∀ a b, t1 ≠ TAbs a b := fun a b hab => habs ⟨a, b, hab⟩
      obtain ⟨b', hb', rfl⟩ := pstep_tapp_some hne hst
      obtain ⟨A, hA, hAs⟩ := ih b' hb'
      exact Typed.tapp_sub hA (hAs.trans hp.sub) hs

theorem Typed.preserve_multistep {e : Env} {t t' : Term} {T : Typ} (h : Typed e t T) {k : Nat}
    (hm : multistep k Impl.pstep t = some t') : ∃ T', Typed e t' T' ∧ Sub e T' T := by
  induction k generalizing t T with
  | zero => simp [Impl.multistep] at hm
  | succ k ih =>
    rw [multistep.eq_2] at hm
    split at hm
    · cases hm; exact ⟨T, h, Sub.reflex h.wf.1 h.wf.2⟩
    · rename_i t'' hst
      obtain ⟨T'', hT'', hs⟩ := h.preserve_pstep t'' hst
      obtain ⟨T', hT', hs'⟩ := ih hT'' hm
      exact ⟨T', hT', hs'.trans hs⟩

/-! ## Back to the fuelled checker -/

/-- `typeCheck` with fuel `n` in place of `1000`. -/
def typeCheckN (n : Nat) (e : Env) (t : Term) (ty : Typ) : Bool :=
  match getTyp n e t with
  | some ty' => subCheck n e ty' ty
  | none => false

theorem typeCheck_eq_typeCheckN (e : Env) (t : Term) (ty : Typ) :
    typeCheck e t ty = typeCheckN 1000 e t ty := rfl

theorem typeCheckN_of_typed {e : Env} {t : Term} {T' T : Typ} (h : Typed e t T') (hs : Sub e T' T) :
    ∃ N, ∀ n, N ≤ n → typeCheckN n e t T = true := by
  obtain ⟨N1, h1⟩ := getTyp_of_typed h
  obtain ⟨N2, h2⟩ := subCheck_of_sub hs
  exact ⟨max N1 N2, fun n hn => by simp only [typeCheckN, h1 n (by omega), h2 n (by omega)]⟩

theorem pstep_preserves_mod_fuel (f : Nat) (t t' : Term) (ty : Typ) :
    getTyp f .Empty t = some ty → pstep t = some t' →
    ∃ N, ∀ n, N ≤ n → typeCheckN n .Empty t' ty = true := by
  intro ht hst
  obtain ⟨T', hT', hs⟩ := (typed_of_getTyp ht).preserve_pstep t' hst
  exact typeCheckN_of_typed hT' hs

theorem multistep_preserves_mod_fuel (f k : Nat) (t t' : Term) (ty : Typ) :
    getTyp f .Empty t = some ty → multistep k pstep t = some t' →
    ∃ N, ∀ n, N ≤ n → typeCheckN n .Empty t' ty = true := by
  intro ht hm
  obtain ⟨T', hT', hs⟩ := (typed_of_getTyp ht).preserve_multistep hm
  exact typeCheckN_of_typed hT' hs

theorem exists_gt_of_eventually {p : Nat → Prop} (h : ∃ N, ∀ n, N ≤ n → p n) (m : Nat) :
    ∃ N, m < N ∧ ∀ n, N ≤ n → p n := by
  obtain ⟨N, hN⟩ := h
  exact ⟨max N (m + 1), by omega, fun n hn => hN n (by omega)⟩

/-- When `prop_SinglePreserve` fails, the failure is fuel only: the reduct type-checks at the
input's type with every fuel from some `N > 1000` on. -/
theorem prop_SinglePreserve_false_fuel (t : Term) (h : prop_SinglePreserve t = some false) :
    ∃ ty t', getTyp 40 .Empty t = some ty ∧ pstep t = some t' ∧
      typeCheckN 1000 .Empty t' ty = false ∧
      ∃ N, 1000 < N ∧ ∀ n, N ≤ n → typeCheckN n .Empty t' ty = true := by
  unfold prop_SinglePreserve at h
  cases hty : getTyp 40 .Empty t with
  | none => rw [hty] at h; cases h
  | some ty =>
    rw [hty] at h
    simp only [Option.some.injEq] at h
    cases hst : pstep t with
    | none => rw [hst] at h; simp [mtypeCheck] at h
    | some t' =>
      rw [hst] at h
      simp only [mtypeCheck, typeCheck_eq_typeCheckN] at h
      exact ⟨ty, t', rfl, rfl, h,
        exists_gt_of_eventually (pstep_preserves_mod_fuel 40 t t' ty hty hst) 1000⟩

/-- When `prop_MultiPreserve` fails, the failure is fuel only: the result of `multistep 40 pstep`
type-checks at the input's type with every fuel from some `N > 1000` on. -/
theorem prop_MultiPreserve_false_fuel (t : Term) (h : prop_MultiPreserve t = some false) :
    ∃ ty t', getTyp 40 .Empty t = some ty ∧ multistep 40 pstep t = some t' ∧
      typeCheckN 1000 .Empty t' ty = false ∧
      ∃ N, 1000 < N ∧ ∀ n, N ≤ n → typeCheckN n .Empty t' ty = true := by
  unfold prop_MultiPreserve at h
  cases hty : getTyp 40 .Empty t with
  | none => rw [hty] at h; cases h
  | some ty =>
    rw [hty] at h
    simp only [Option.some.injEq] at h
    cases hst : multistep 40 pstep t with
    | none => rw [hst] at h; simp [mtypeCheck] at h
    | some t' =>
      rw [hst] at h
      simp only [mtypeCheck, typeCheck_eq_typeCheckN] at h
      exact ⟨ty, t', rfl, rfl, h,
        exists_gt_of_eventually (multistep_preserves_mod_fuel 40 40 t t' ty hty hst) 1000⟩

end SystemF.Lib
