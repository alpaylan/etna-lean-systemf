import EtnaLean.SystemF.Claims.tshift_tvar_all.Basic
/-!
# SystemF/tshift_tvar_all: bug soundness, families A and C

Both families compare the reduct's type with the input's: the reduct is typed (if at all) at a type
that is not a subtype of the input's (`Refuted`). The context around the redex is a chain of `λ` /
`Λ` binders, which give both types the same `Arr` / `All` prefix (`Refuted.abs`, `Refuted.tabs`).

**Family A** (`famA_refuted`). `x : ∀<:u. 0` is used in a type-application redex
`(Λ<:B. body)[S]` whose `body` is a binder chain ending in `x` or `x [r]`. In the input `x` is read
under `B` and under the `c` `Λ`s of `body`, so the buggy `getVar` gives `bump (c+1) (∀<:u. 0)`
(`∀<:bump (c+1) u. TVar (c+1)`: the bound variable now points outside the quantifier), and `tsubst`
at cutoff `c` puts `S` there. In the reduct `B` is gone, and `x` has `bump c (∀<:u. 0)`. Following
`body` (`body_refuted`), `subCheck` meets `TVar c` (resp. `TVar (c-1)`) against a bump of `S`, goes
to that variable's bound, and b's `headNotSub` refutes the comparison by head constructor
(`subCheck_false_of_headNotSub`). `annotBound` is that bound: `u`, the outer bound `u` names, or
the bound of `body`'s first `Λ`. A bare `TApp (TApp (Λ<:B. x) S) r` is `tapp2_refuted`.

**Family C** (`famC_refuted`). `(Λ<:∀<:a.0. λy:0. y [r]) [∀<:a'.0]`: `getBound` shifts the bound
to `∀<:_. 1`, so the input has type `S → S`, the reduct `S → r'`, and `r'` (`Top` or an arrow) is
not below the `∀` `S`.

Fuel plays no role: every statement holds at every fuel.
-/

namespace SystemF.Claims.tshift_tvar_all
open SystemF Typ Term Env

/-- `t` steps to `t'`, and no type of `t'` is a subtype of a type of `t`, at any fuel, in any
environment with `e`'s bounds. -/
def Refuted (e : Env) (t : Term) : Prop :=
  ∃ t', Sb.pstep t = some t' ∧
    ∀ f T, Sb.getTyp f e t = some T → ∀ n T', Sb.getTyp n e t' = some T' →
      ∀ m E, bounds E = bounds e → Sb.subCheck m E T' T = false

theorem Refuted.abs {e : Env} {ty : Typ} {t : Term} (h : Refuted (EVar e ty) t) :
    Refuted e (Abs ty t) := by
  obtain ⟨t', ht', H⟩ := h
  refine ⟨Abs ty t', by rw [pstep_abs, ht']; rfl, fun f T hT n T' hT' m E hE => ?_⟩
  obtain ⟨T2, hT2, rfl⟩ := getTyp_abs_inv hT
  obtain ⟨T2', hT2', rfl⟩ := getTyp_abs_inv hT'
  exact subCheck_arr_false (fun m => H f T2 hT2 n T2' hT2' m E (by simpa [bounds] using hE)) m

theorem Refuted.tabs {e : Env} {d : Typ} {t : Term} (h : Refuted (EBound e d) t) :
    Refuted e (TAbs d t) := by
  obtain ⟨t', ht', H⟩ := h
  refine ⟨TAbs d t', by rw [pstep_tabs, ht']; rfl, fun f T hT n T' hT' m E hE => ?_⟩
  obtain ⟨T2, hT2, rfl⟩ := getTyp_tabs_inv hT
  obtain ⟨T2', hT2', rfl⟩ := getTyp_tabs_inv hT'
  exact subCheck_all_false (fun m => H f T2 hT2 n T2' hT2' m (EBound E d)
    (by simp [bounds, hE])) m

/-- `Refuted` at the top: P fails. -/
theorem prop_false_of_refuted {t : Term} (h : Refuted .Empty t) {T : Typ}
    (hT : Sb.getTyp 40 .Empty t = some T) :
    ∃ t', Sb.pstep t = some t' ∧ Sb.typeCheck .Empty t' T = false := by
  obtain ⟨t', ht', H⟩ := h
  refine ⟨t', ht', ?_⟩
  simp only [Sb_tshift_tvar_all.typeCheck]
  split
  · rename_i T' hT'
    exact H 40 T hT 1000 T' hT' 1000 .Empty rfl
  · rfl

/-! ## Family A -/

theorem tsubst_bump_tvar_eq (c : Nat) (S : Typ) : Sb.tsubst (TVar c) c (bump c S) = bump c S := by
  simp [Sb_tshift_tvar_all.tsubst]

theorem bump_ne_tvar_below {c j : Nat} {S : Typ} (h : j < c) : bump c S ≠ TVar j := by
  intro h'; have := bump_eq_tvar h'; omega

/-- A binder chain ending in the variable (`binderChainRefs`) does not step. -/
theorem pstep_binderChain (S : Typ) : ∀ (body : Term) (seen : Bool) (outer : Option Typ) (n : Nat),
    binderChainRefs S seen outer n body = true → Sb.pstep body = none := by
  intro body
  induction body with
  | Var j => intro _ _ _ _; exact pstep_var j
  | Abs ty b ih =>
    intro seen outer n h
    simp only [binderChainRefs] at h
    rw [pstep_abs, ih _ _ _ h]; rfl
  | TAbs ty b ih =>
    intro seen outer n h
    cases seen <;> simp only [binderChainRefs] at h <;> (rw [pstep_tabs, ih _ _ _ h]; rfl)
  | App _ _ _ _ => intro seen outer n h; cases seen <;> cases outer <;> simp [binderChainRefs] at h
  | TApp t r _ =>
    intro seen outer n h
    cases t with
    | Var j => rw [pstep_tapp r (by intro a b hab; cases hab), pstep_var]; rfl
    | _ => cases seen <;> cases outer <;> simp [binderChainRefs] at h

/-- Family A, inside the redex: the binder chain `body`, after `c` of its `Λ`s (input
environment `e1`, which also has the redex's `Λ`; reduct environment `e2`; `subCheck`
environment `E`). -/
theorem body_refuted (S u : Typ) (bs : List Typ) : ∀ (body : Term) (seen : Bool)
    (outer : Option Typ) (n c : Nat) (e1 e2 E : Env),
    binderChainRefs S seen outer n body = true →
    Sb.getVar e1 n = some (bump (c + 1) (All u (TVar 0))) →
    Sb.getVar e2 n = some (bump c (All u (TVar 0))) →
    (seen = false → c = 0 ∧ outer = annotBound bs u S ∧ bounds E = bs) →
    (seen = true → 1 ≤ c ∧ ∃ d, outer = some d ∧ nthTyp (bounds E) (c - 1) = some (Sb.tsubst d 0 S)) →
    ∀ f Tb, Sb.getTyp f e1 body = some Tb →
    ∀ k T', Sb.getTyp k e2 (Sb.substTyp body c (bump c S)) = some T' →
    ∀ m, Sb.subCheck m E T' (Sb.tsubst Tb c (bump c S)) = false := by
  intro body
  induction body with
  | Abs A b ih =>
    intro seen outer n c e1 e2 E h h1 h2 hf ht f Tb hTb k T' hT' m
    simp only [binderChainRefs] at h
    obtain ⟨Tb', hTb', rfl⟩ := getTyp_abs_inv hTb
    simp only [Sb_tshift_tvar_all.substTyp] at hT'
    obtain ⟨T'', hT'', rfl⟩ := getTyp_abs_inv hT'
    simp only [Sb_tshift_tvar_all.tsubst]
    exact subCheck_arr_false (fun m => ih seen outer (n + 1) c _ _ E h (by simpa using h1)
      (by simpa using h2) hf ht f Tb' hTb' k T'' hT'' m) m
  | TAbs D b ih =>
    intro seen outer n c e1 e2 E h h1 h2 hf ht f Tb hTb k T' hT' m
    obtain ⟨Tb', hTb', rfl⟩ := getTyp_tabs_inv hTb
    simp only [Sb_tshift_tvar_all.substTyp] at hT'
    obtain ⟨T'', hT'', rfl⟩ := getTyp_tabs_inv hT'
    simp only [Sb_tshift_tvar_all.tsubst, tshift_eq_bump, bump_bump, Nat.add_comm 1 c]
    simp only [tshift_eq_bump, bump_bump, Nat.add_comm 1 c] at hT''
    apply subCheck_all_false
    intro m
    cases seen with
    | false =>
      simp only [binderChainRefs] at h
      obtain ⟨rfl, -, hE⟩ := hf rfl
      exact ih true (some D) n 1 _ _ _ h (by simp [h1, bump_bump])
        (by simp [h2]) (by simp) (fun _ => ⟨Nat.le_refl _, D, rfl, by simp [bounds, nthTyp]⟩)
        f Tb' hTb' k T'' hT'' m
    | true =>
      simp only [binderChainRefs] at h
      obtain ⟨hc, d, rfl, hd⟩ := ht rfl
      refine ih true (some d) n (c + 1) _ _ _ h (by simp [h1, bump_bump])
        (by simp [h2, bump_bump]) (by simp) (fun _ => ⟨by omega, d, rfl, ?_⟩)
        f Tb' hTb' k T'' hT'' m
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      simpa [bounds, nthTyp] using hd
  | Var j =>
    intro seen outer n c e1 e2 E h h1 h2 hf ht f Tb hTb k T' hT' m
    cases outer with
    | none => cases seen <;> simp [binderChainRefs] at h
    | some o =>
    simp only [binderChainRefs, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hns⟩ := h
    have hTb' := getTyp_var_inv hTb
    rw [h1] at hTb'; cases hTb'
    simp only [Sb_tshift_tvar_all.substTyp] at hT'
    have hT'' := getTyp_var_inv hT'
    rw [h2] at hT''; cases hT''
    have hS := headNotSub_ne_top hns
    simp only [bump, Nat.zero_add, Sb_tshift_tvar_all.tsubst, tshift_eq_bump, bump_bump,
      Nat.add_comm 1 c, Nat.lt_irrefl, ite_false, ite_true]
    apply subCheck_all_false
    intro m
    apply subCheck_tvar_false (bump_ne_top hS) (bump_ne_tvar_below (by omega))
    intro B hB m
    rw [getBound_eq] at hB
    cases seen with
    | true =>
      obtain ⟨hc, d, hd, hdE⟩ := ht rfl
      cases hd
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      simp only [bounds, nthTyp, Nat.add_sub_cancel] at hB hdE
      rw [hdE] at hB; cases hB
      exact subCheck_false_of_headNotSub hns
        (by rw [typHead_bump, typHead_tsubst 0 S (headNotSub_head hns)]) (by simp)
    | false =>
      obtain ⟨rfl, hout, hE⟩ := hf rfl
      simp only [bounds, nthTyp, Option.map_some, Option.some.injEq] at hB
      subst hB
      -- the bound of `x`'s quantifier, `tsubst (bump 1 u) 0 S`, at index 0
      cases u with
      | TVar i =>
        simp only [annotBound] at hout
        split at hout
        · simp at hout
        · rename_i hSi
          simp only [bump, Sb_tshift_tvar_all.tsubst, ite_false, Nat.add_sub_cancel,
            Nat.not_lt_zero, Nat.add_one_ne_zero]
          apply subCheck_tvar_false (bump_ne_top hS)
          · intro hb; apply hSi; cases S <;> simp_all [bump]
          · intro B hB m
            rw [getBound_eq] at hB
            simp only [bounds, nthTyp, hE, ← hout, Option.map_some, Option.some.injEq] at hB
            subst hB
            exact subCheck_false_of_headNotSub hns (by simp) (by simp)
      | Top =>
        simp only [annotBound, Option.some.injEq] at hout; subst hout
        exact subCheck_false_of_headNotSub hns (by simp [bump, Sb_tshift_tvar_all.tsubst]) (by simp)
      | Arr a b =>
        simp only [annotBound, Option.some.injEq] at hout; subst hout
        exact subCheck_false_of_headNotSub hns (by simp [bump, Sb_tshift_tvar_all.tsubst, typHead])
          (by simp)
      | All a b =>
        simp only [annotBound, Option.some.injEq] at hout; subst hout
        exact subCheck_false_of_headNotSub hns (by simp [bump, Sb_tshift_tvar_all.tsubst, typHead])
          (by simp)
  | TApp t r _ =>
    intro seen outer n c e1 e2 E h h1 h2 hf ht f Tb hTb k T' hT' m
    cases t with
    | Var j =>
      have hjn : j = n := by
        cases seen <;> cases outer <;> simp_all [binderChainRefs]
      subst hjn
      obtain ⟨T1, A, B, hT1, hp, rfl⟩ := getTyp_tapp_inv hTb
      have hT1' := getTyp_var_inv hT1
      rw [h1] at hT1'; cases hT1'
      have := promoteTVar_of_head (by simp [bump, typHead]) hp
      simp only [bump, All.injEq] at this
      obtain ⟨-, rfl⟩ := this
      simp only [Sb_tshift_tvar_all.substTyp] at hT'
      obtain ⟨T2, A2, B2, hT2, hp2, rfl⟩ := getTyp_tapp_inv hT'
      have hT2' := getTyp_var_inv hT2
      rw [h2] at hT2'; cases hT2'
      have := promoteTVar_of_head (by simp [bump, typHead]) hp2
      simp only [bump, All.injEq] at this
      obtain ⟨-, rfl⟩ := this
      cases seen with
      | false =>
        simp only [binderChainRefs, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨-, hns⟩ := h
        obtain ⟨rfl, -, -⟩ := hf rfl
        simp only [Nat.zero_add, Sb_tshift_tvar_all.tsubst, Nat.lt_irrefl, ite_false, ite_true,
          bump_zero, Nat.not_lt_zero]
        exact subCheck_false_of_headNotSub hns
          (typHead_tsubst _ _ (headNotSub_head hns)) rfl
      | true =>
        obtain ⟨hc, d, rfl, hdE⟩ := ht rfl
        simp only [binderChainRefs, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨-, hns⟩ := h
        obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
        have hS := headNotSub_ne_top hns
        simp only [Sb_tshift_tvar_all.tsubst, Nat.lt_irrefl, ite_false, ite_true, Nat.zero_add,
          Nat.add_sub_cancel, Nat.not_lt_zero, Nat.add_one_ne_zero]
        apply subCheck_tvar_false (bump_ne_top hS) (bump_ne_tvar_below (by omega))
        intro B hB m
        rw [getBound_eq] at hB
        simp only [Nat.add_sub_cancel] at hdE
        rw [hdE] at hB; cases hB
        exact subCheck_false_of_headNotSub hns
          (by rw [typHead_bump, typHead_tsubst 0 S (headNotSub_head hns)]) (by simp)
    | _ => cases seen <;> cases outer <;> simp [binderChainRefs] at h
  | App _ _ _ _ => intro seen outer _ _ _ _ _ h; cases seen <;> cases outer <;> simp [binderChainRefs] at h

/-- `typHead (tsubst (bump 1 S) 0 r) = typHead S`. -/
theorem typHead_tsubst_bump (S r : Typ) : typHead (Sb.tsubst (bump 1 S) 0 r) = typHead S := by
  cases S <;> simp [bump, Sb_tshift_tvar_all.tsubst, typHead]

/-- Family A with the extra type argument: `(Λ<:B. x) [S] [r]`. -/
theorem tapp2_refuted {e : Env} {n : Nat} {u B S r : Typ}
    (hx : Sb.getVar e n = some (All u (TVar 0))) (hns : headNotSub r S = true) :
    Refuted e (TApp (TApp (TAbs B (Var n)) S) r) := by
  have hne : ∀ a b, TApp (TAbs B (Var n)) S ≠ TAbs a b := by intro a b hab; cases hab
  refine ⟨TApp (Var n) r, by rw [pstep_tapp r hne, pstep_tbeta]; simp [red_var,
    Sb_tshift_tvar_all.substTyp], fun f T hT k T' hT' m E _ => ?_⟩
  obtain ⟨T1, A1, B1, hT1, hp1, rfl⟩ := getTyp_tapp_inv hT
  obtain ⟨T0, A0, B0, hT0, hp0, rfl⟩ := getTyp_tapp_inv hT1
  obtain ⟨V, hV, rfl⟩ := getTyp_tabs_inv hT0
  have hV' := getTyp_var_inv hV
  simp only [getVar_ebound, hx, Option.map_some, Option.some.injEq] at hV'
  subst hV'
  have := promoteTVar_of_head (by simp [typHead]) hp0
  simp only [All.injEq] at this; obtain ⟨rfl, rfl⟩ := this
  simp only [bump, Sb_tshift_tvar_all.tsubst, Nat.zero_add, Nat.lt_irrefl, ite_false, ite_true,
    tshift_eq_bump] at hp1
  have := promoteTVar_of_head (by simp [typHead]) hp1
  simp only [All.injEq] at this; obtain ⟨rfl, rfl⟩ := this
  obtain ⟨T2, A2, B2, hT2, hp2, rfl⟩ := getTyp_tapp_inv hT'
  have hT2' := getTyp_var_inv hT2
  rw [hx] at hT2'; cases hT2'
  have := promoteTVar_of_head (by simp [typHead]) hp2
  simp only [All.injEq] at this; obtain ⟨-, rfl⟩ := this
  simp only [Sb_tshift_tvar_all.tsubst, Nat.lt_irrefl, ite_false, ite_true]
  exact subCheck_false_of_headNotSub hns rfl (typHead_tsubst_bump S r)

/-- Family A after `x`'s binder: a chain of `λ`s, then the redex. -/
theorem absChain_refuted (bs : List Typ) (u : Typ) : ∀ (t : Term) (n : Nat) (e : Env),
    absChainToTyRedex bs u n t = true → bounds e = bs → Sb.getVar e n = some (All u (TVar 0)) →
    Refuted e t := by
  intro t
  induction t with
  | Abs ty t ih =>
    intro n e h he hx
    simp only [absChainToTyRedex] at h
    exact (ih (n + 1) (EVar e ty) h (by simpa [bounds] using he) (by simpa using hx)).abs
  | TApp t S _ =>
    intro n e h he hx
    cases t with
    | TAbs B body =>
      simp only [absChainToTyRedex] at h
      have hnone := pstep_binderChain S body _ _ _ h
      refine ⟨Sb.substTyp body 0 S, by rw [pstep_tbeta, red_of_none hnone],
        fun f T hT k T' hT' m E hE => ?_⟩
      obtain ⟨T1, A, Bt, hT1, hp, rfl⟩ := getTyp_tapp_inv hT
      obtain ⟨Tb, hTb, rfl⟩ := getTyp_tabs_inv hT1
      have := promoteTVar_of_head (by simp [typHead]) hp
      simp only [All.injEq] at this; obtain ⟨rfl, rfl⟩ := this
      have := body_refuted S u bs body false _ n 0 _ e E h
        (by simp [hx, bump]) (by simpa using hx) (fun _ => ⟨rfl, rfl, hE.trans he⟩)
        (fun h => by cases h) f _ hTb k T' (by simpa using hT') m
      simpa using this
    | TApp t2 S' =>
      cases t2 with
      | TAbs B b =>
        cases b with
        | Var j =>
          simp only [absChainToTyRedex, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, hns⟩ := h
          exact tapp2_refuted hx hns
        | _ => simp [absChainToTyRedex] at h
      | _ => simp [absChainToTyRedex] at h
    | _ => simp [absChainToTyRedex] at h
  | _ => intro n e h; simp [absChainToTyRedex] at h

/-- **Family A.** -/
theorem famA_refuted : ∀ (t : Term) (bs : List Typ) (e : Env), famA bs t = true → bounds e = bs →
    Refuted e t := by
  intro t
  induction t with
  | Abs ty t ih =>
    intro bs e h he
    simp only [famA, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rename_i u
        exact (absChain_refuted bs u t 0 _ h (by simpa [bounds] using he) (by simp)).abs
      · simp at h
    · exact (ih bs (EVar e ty) h (by simpa [bounds] using he)).abs
  | TAbs d t ih =>
    intro bs e h he
    simp only [famA] at h
    exact (ih (d :: bs) (EBound e d) h (by simp [bounds, he])).tabs
  | _ => intro bs e h; simp [famA] at h

/-! ## Family C -/

theorem headNotSub_all {r : Typ} (h : notAllNorTVar r = true) (a b : Typ) :
    headNotSub r (All a b) = true := by
  cases r <;> simp_all [notAllNorTVar, headNotSub, typHead]

/-- The family-C redex. -/
theorem famC_core_refuted {e : Env} {a a' r : Typ} (hr : notAllNorTVar r = true) :
    Refuted e (TApp (TAbs (All a (TVar 0)) (Abs (TVar 0) (TApp (Var 0) r))) (All a' (TVar 0))) := by
  have hnone : Sb.pstep (Abs (TVar 0) (TApp (Var 0) r)) = none := by
    rw [pstep_abs, pstep_tapp r (by intro a b hab; cases hab), pstep_var]; rfl
  refine ⟨_, by rw [pstep_tbeta, red_of_none hnone], fun f T hT k T' hT' m E _ => ?_⟩
  obtain ⟨T1, A, B, hT1, hp, rfl⟩ := getTyp_tapp_inv hT
  obtain ⟨Tb, hTb, rfl⟩ := getTyp_tabs_inv hT1
  have := promoteTVar_of_head (by simp [typHead]) hp
  simp only [All.injEq] at this; obtain ⟨rfl, rfl⟩ := this
  obtain ⟨Tc, hTc, rfl⟩ := getTyp_abs_inv hTb
  obtain ⟨Ty, A1, B1, hTy, hp1, rfl⟩ := getTyp_tapp_inv hTc
  have hTy' := getTyp_var_inv hTy
  simp only [getVar_evar_zero, Option.some.injEq] at hTy'; subst hTy'
  -- `promoteTVar` reads the shifted bound `∀<:bump 1 a. TVar 1`
  have hB1 : B1 = TVar 1 := by
    cases f with
    | zero => simp [Sb_tshift_tvar_all.promoteTVar] at hp1
    | succ f =>
      simp only [Sb_tshift_tvar_all.promoteTVar, getBound_eq, bounds, nthTyp, Option.map_some,
        bump, Nat.zero_add] at hp1
      have := promoteTVar_of_head (by simp [typHead]) hp1
      simp only [All.injEq] at this; exact this.2
  subst hB1
  simp only [Sb_tshift_tvar_all.substTyp, Sb_tshift_tvar_all.tsubst, Nat.lt_irrefl, ite_false,
    ite_true, Nat.not_lt_zero] at hT' ⊢
  obtain ⟨Tc', hTc', rfl⟩ := getTyp_abs_inv hT'
  obtain ⟨Ty', A2, B2, hTy', hp2, rfl⟩ := getTyp_tapp_inv hTc'
  have hTy'' := getTyp_var_inv hTy'
  simp only [getVar_evar_zero, Option.some.injEq] at hTy''; subst hTy''
  have := promoteTVar_of_head (by simp [typHead]) hp2
  simp only [All.injEq] at this; obtain ⟨rfl, rfl⟩ := this
  simp only [Sb_tshift_tvar_all.tsubst, Nat.lt_irrefl, ite_false, ite_true]
  exact subCheck_arr_false (fun m => subCheck_false_of_headNotSub (headNotSub_all hr _ (TVar 0))
    (typHead_tsubst _ _ (by cases r <;> simp_all [notAllNorTVar, typHead])) rfl) m

/-- **Family C.** -/
theorem famC_refuted : ∀ (t : Term) (e : Env), famC t = true → Refuted e t := by
  intro t
  induction t with
  | Abs ty t ih => intro e h; simp only [famC] at h; exact (ih _ h).abs
  | TAbs d t ih => intro e h; simp only [famC] at h; exact (ih _ h).tabs
  | TApp t S _ =>
    intro e h
    unfold famC at h
    split at h
    · rename_i heq; cases heq
    · rename_i heq; cases heq
    · rename_i heq; cases heq; exact famC_core_refuted h
    · simp at h
  | _ => intro e h; simp [famC] at h

end SystemF.Claims.tshift_tvar_all
