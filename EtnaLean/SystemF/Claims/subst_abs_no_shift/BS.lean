import EtnaLean.SystemF.Claims.subst_abs_no_shift.Pred
/-!
# SystemF/subst_abs_no_shift: bug soundness

Every valid member of b fails P on the buggy code. Only the definitions of
`SystemF.Sb_subst_abs_no_shift` are used (no `Lib`).

A member is a binder spine around `App (Abs B body) (Var k)` with `body` a binder chain ending in
the redex λ's variable under `m ≥ 1` inner λs. `pstep` contracts exactly that redex (the chain has
no redex), and the buggy `subst` leaves `Var k` unshifted, so the reduct is the spine around the
chain ending in `Var k`. The input's type and the reduct's type have the same `Arr` / `All` prefix,
so `subCheck` on them descends (one unit of fuel per constructor, adding the `All` bounds to the
type-binder environment) to `subCheck n' ebo capTy occTy` with `n' ≤ 1000`, where `capTy` is the
type of the binder `Var k` names in the reduct, i.e. the binder `capturingIndex k m` at the input's
occurrence (`getVar_capturingIndex`). b says that check is false at fuel 1000, hence (fuel
monotonicity, `subCheck_mono`) at `n'`.
-/

namespace SystemF.Claims.subst_abs_no_shift.BS
open SystemF Typ Term Env SystemF.Sb_subst_abs_no_shift SystemF.Claims.subst_abs_no_shift

/-! ## Fuel monotonicity of `subCheck` -/

theorem subCheck_mono : ∀ (n m : Nat) (e : Env) (S T : Typ),
    subCheck n e S T = true → n ≤ m → subCheck m e S T = true := by
  intro n
  induction n with
  | zero => intro m e S T h; simp [subCheck] at h
  | succ n ih =>
    intro m e S T h hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have ih' : ∀ e S T, subCheck n e S T = true → subCheck m e S T = true :=
      fun e S T h => ih m e S T h (by omega)
    cases T with
    | Top => simpa only [subCheck] using h
    | TVar y =>
      cases S with
      | TVar x =>
        simp only [subCheck] at h ⊢
        split at h
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ‹_›)]; exact h
        · rw [ite_eq_right_of_eq_false _ _ (eq_false ‹_›)]
          split at h
          · exact ih' _ _ _ h
          · simp at h
      | _ => simp [subCheck] at h
    | Arr T1 T2 =>
      cases S with
      | TVar x =>
        simp only [subCheck] at h ⊢
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp))] at h ⊢
        split at h
        · exact ih' _ _ _ h
        · simp at h
      | Arr S1 S2 =>
        simp only [subCheck, Bool.and_eq_true] at h ⊢
        exact ⟨ih' _ _ _ h.1, ih' _ _ _ h.2⟩
      | _ => simp [subCheck] at h
    | All T1 T2 =>
      cases S with
      | TVar x =>
        simp only [subCheck] at h ⊢
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp))] at h ⊢
        split at h
        · exact ih' _ _ _ h
        · simp at h
      | All S1 S2 =>
        simp only [subCheck, Bool.and_eq_true] at h ⊢
        exact ⟨ih' _ _ _ h.1, ih' _ _ _ h.2⟩
      | _ => simp [subCheck] at h

/-! ## Descent of `subCheck` through equal `Arr` / `All` heads -/

theorem subCheck_arr_same {n : Nat} {e : Env} {c R T : Typ}
    (h : subCheck n e (Arr c R) (Arr c T) = true) :
    ∃ n0, n = n0 + 1 ∧ subCheck n0 e R T = true := by
  cases n with
  | zero => simp [subCheck] at h
  | succ n0 =>
    simp only [subCheck, Bool.and_eq_true] at h
    exact ⟨n0, rfl, h.2⟩

theorem subCheck_all_same {n : Nat} {e : Env} {d R T : Typ}
    (h : subCheck n e (All d R) (All d T) = true) :
    ∃ n0, n = n0 + 1 ∧ subCheck n0 (EBound e d) R T = true := by
  cases n with
  | zero => simp [subCheck] at h
  | succ n0 =>
    simp only [subCheck, Bool.and_eq_true] at h
    exact ⟨n0, rfl, h.2⟩

/-! ## `getTyp` on binders and on the redex -/

theorem getTyp_abs {f : Nat} {e : Env} {c : Typ} {b : Term} {T : Typ}
    (h : getTyp f e (Abs c b) = some T) : ∃ T', getTyp f (EVar e c) b = some T' ∧ T = Arr c T' := by
  simp only [getTyp] at h
  split at h
  · rename_i T' hT'; simp only [Option.some.injEq] at h; exact ⟨T', hT', h.symm⟩
  · simp at h

theorem getTyp_tabs {f : Nat} {e : Env} {d : Typ} {b : Term} {T : Typ}
    (h : getTyp f e (TAbs d b) = some T) :
    ∃ T', getTyp f (EBound e d) b = some T' ∧ T = All d T' := by
  simp only [getTyp] at h
  split at h
  · rename_i T' hT'; simp only [Option.some.injEq] at h; exact ⟨T', hT', h.symm⟩
  · simp at h

theorem getTyp_var {f : Nat} {e : Env} {j : Nat} {T : Typ} (h : getTyp f e (Var j) = some T) :
    getVar e j = some T := by
  simp only [getTyp] at h
  split at h
  · exact h
  · simp at h

theorem promoteTVar_arr {f : Nat} {e : Env} {A B R : Typ} (h : promoteTVar f e (Arr A B) = some R) :
    R = Arr A B := by
  cases f with
  | zero => simp [promoteTVar] at h
  | succ f =>
    simp only [promoteTVar] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h; exact h.symm

/-- The redex `App (Abs b body) a` has the type of `body` (when it has one). -/
theorem getTyp_redex {f : Nat} {e : Env} {b : Typ} {body a : Term} {T : Typ}
    (h : getTyp f e (App (Abs b body) a) = some T) : getTyp f (EVar e b) body = some T := by
  simp only [getTyp] at h
  cases hb : getTyp f (EVar e b) body with
  | none => simp [hb] at h
  | some Tb =>
    simp only [hb] at h
    cases hp : promoteTVar f e (Arr b Tb) with
    | none => simp [hp] at h
    | some Pr =>
      cases promoteTVar_arr hp
      simp only [hp] at h
      cases ha : getTyp f e a with
      | none => simp [ha] at h
      | some A =>
        simp only [ha] at h
        split at h
        · exact h
        · simp at h

/-! ## The environment at the occurrence -/

/-- `Ins m e e'`: `e'` is `e` with one term variable inserted under `m` term binders. -/
inductive Ins : Nat → Env → Env → Prop where
  | here (e : Env) (U : Typ) : Ins 0 e (EVar e U)
  | var {k : Nat} {e e' : Env} (T : Typ) : Ins k e e' → Ins (k + 1) (EVar e T) (EVar e' T)
  | bound {k : Nat} {e e' : Env} (T : Typ) : Ins k e e' → Ins k (EBound e T) (EBound e' T)

/-- Index `k` read in the environment without the inserted variable names the binder
`capturingIndex k m` of the environment with it. -/
theorem getVar_capturingIndex {m : Nat} {e e' : Env} (h : Ins m e e') (k : Nat) :
    getVar e' (capturingIndex k m) = getVar e k := by
  induction h generalizing k with
  | here e U => simp [capturingIndex, getVar]
  | @var m e e' T h ih =>
    cases k with
    | zero => simp [capturingIndex, getVar]
    | succ j =>
      have := ih j
      by_cases hj : j < m
      · simp only [capturingIndex, hj, ite_true] at this
        simp only [capturingIndex, show j + 1 < m + 1 by omega, ite_true, getVar]
        simpa using this
      · simp only [capturingIndex, hj, ite_false] at this
        simp only [capturingIndex, show ¬ j + 1 < m + 1 by omega, ite_false, getVar]
        simpa using this
  | bound T h ih => simp only [getVar, ih k]

/-! ## The chain: no redex, and the buggy substitution -/

theorem pstep_of_chain : ∀ (body : Term) (e eb : Env) (m : Nat) (r : Env × Env × Nat),
    binderChainToBound e eb m body = some r → pstep body = none
  | Abs c b, e, eb, m, r, h => by
    simp only [binderChainToBound] at h
    simp [pstep, pstep_of_chain b _ _ _ r h]
  | TAbs d b, e, eb, m, r, h => by
    simp only [binderChainToBound] at h
    simp [pstep, pstep_of_chain b _ _ _ r h]
  | Var _, _, _, _, _, _ => rfl
  | App _ _, _, _, _, _, h => by simp [binderChainToBound] at h
  | TApp _ _, _, _, _, _, h => by simp [binderChainToBound] at h

/-- Down the chain, a successful `subCheck` of the reduct's type against the input's descends to
the occurrence: the capturing binder's type against the occurrence's, at fuel `n' ≤ n`. `e1` is the
input's typing environment, `e2` the reduct's (without the redex λ's variable), `eb` the
type-binder environment of `subCheck`. -/
theorem chain_descent : ∀ (body : Term) (e1 e2 eb : Env) (m : Nat) (eo ebo : Env) (m' k f g n : Nat)
    (T R : Typ),
    Ins m e2 e1 → binderChainToBound e1 eb m body = some (eo, ebo, m') →
    getTyp f e1 body = some T → getTyp g e2 (subst body m (Var k)) = some R →
    subCheck n eb R T = true →
    ∃ n', n' ≤ n ∧ ∃ A B, getVar eo (capturingIndex k m') = some A ∧ getVar eo m' = some B ∧
      subCheck n' ebo A B = true
  | Abs c b, e1, e2, eb, m, eo, ebo, m', k, f, g, n, T, R, hins, hc, hT, hR, hs => by
    simp only [binderChainToBound] at hc
    obtain ⟨T', hT', rfl⟩ := getTyp_abs hT
    simp only [subst] at hR
    obtain ⟨R', hR', rfl⟩ := getTyp_abs hR
    obtain ⟨n0, rfl, hs0⟩ := subCheck_arr_same hs
    rw [Nat.add_comm] at hR'
    obtain ⟨n', hn', hrest⟩ :=
      chain_descent b _ _ _ _ _ _ _ _ _ _ _ _ _ (Ins.var c hins) hc hT' hR' hs0
    exact ⟨n', by omega, hrest⟩
  | TAbs d b, e1, e2, eb, m, eo, ebo, m', k, f, g, n, T, R, hins, hc, hT, hR, hs => by
    simp only [binderChainToBound] at hc
    obtain ⟨T', hT', rfl⟩ := getTyp_tabs hT
    simp only [subst, shiftTyp] at hR
    obtain ⟨R', hR', rfl⟩ := getTyp_tabs hR
    obtain ⟨n0, rfl, hs0⟩ := subCheck_all_same hs
    obtain ⟨n', hn', hrest⟩ :=
      chain_descent b _ _ _ _ _ _ _ _ _ _ _ _ _ (Ins.bound d hins) hc hT' hR' hs0
    exact ⟨n', by omega, hrest⟩
  | Var j, e1, e2, eb, m, eo, ebo, m', k, f, g, n, T, R, hins, hc, hT, hR, hs => by
    simp only [binderChainToBound] at hc
    split at hc
    · rename_i hj
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      obtain ⟨rfl, -⟩ := hj
      simp only [subst, Nat.lt_irrefl, ite_false, ite_true] at hR
      refine ⟨n, Nat.le_refl n, R, T, ?_, getTyp_var hT, hs⟩
      rw [getVar_capturingIndex hins k]
      exact getTyp_var hR
    · simp at hc
  | App _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, _, _, _ => by
    simp [binderChainToBound] at hc
  | TApp _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, _, _, _ => by
    simp [binderChainToBound] at hc

/-! ## The redex and the spine -/

/-- A captured redex steps, and its reduct's type is never a subtype of its own (for fuel ≤ 1000,
in the type-binder environment `eb`). -/
theorem capturedRedex_bs : ∀ (t : Term) (e eb : Env), capturedRedex e eb t = true →
    ∃ t', pstep t = some t' ∧ ∀ f g n T R, n ≤ 1000 → getTyp f e t = some T →
      getTyp g e t' = some R → subCheck n eb R T = true → False
  | App (Abs b body) (Var k), e, eb, h => by
    simp only [capturedRedex] at h
    cases hc : binderChainToBound (EVar e b) eb 0 body with
    | none => simp [hc] at h
    | some r =>
      obtain ⟨eo, ebo, m⟩ := r
      simp only [hc] at h
      cases ha : getVar eo (capturingIndex k m) with
      | none => simp [ha] at h
      | some capTy =>
        cases hb : getVar eo m with
        | none => simp [ha, hb] at h
        | some occTy =>
          simp only [ha, hb, Bool.not_eq_true'] at h
          refine ⟨subst body 0 (Var k), ?_, ?_⟩
          · simp [pstep, pstep_of_chain body _ _ _ _ hc, fromMaybe]
          · intro f g n T R hn hT hR hs
            obtain ⟨n', hn', A, B, hA, hB, hAB⟩ :=
              chain_descent body _ _ _ _ _ _ _ _ _ _ _ _ _ (Ins.here e b) hc (getTyp_redex hT) hR hs
            rw [ha] at hA; rw [hb] at hB
            cases hA; cases hB
            have := subCheck_mono n' 1000 _ _ _ hAB (by omega)
            rw [h] at this; cases this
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

/-- Through the binder spine: the term steps, and its reduct's type is never a subtype of its own. -/
theorem binderSpine_bs : ∀ (t : Term) (e eb : Env), binderSpine e eb t = true →
    ∃ t', pstep t = some t' ∧ ∀ f g n T R, n ≤ 1000 → getTyp f e t = some T →
      getTyp g e t' = some R → subCheck n eb R T = true → False
  | Abs c b, e, eb, h => by
    simp only [binderSpine] at h
    obtain ⟨b', hb', hbad⟩ := binderSpine_bs b _ _ h
    refine ⟨Abs c b', by simp [pstep, hb'], ?_⟩
    intro f g n T R hn hT hR hs
    obtain ⟨T', hT', rfl⟩ := getTyp_abs hT
    obtain ⟨R', hR', rfl⟩ := getTyp_abs hR
    obtain ⟨n0, rfl, hs0⟩ := subCheck_arr_same hs
    exact hbad f g n0 T' R' (by omega) hT' hR' hs0
  | TAbs d b, e, eb, h => by
    simp only [binderSpine] at h
    obtain ⟨b', hb', hbad⟩ := binderSpine_bs b _ _ h
    refine ⟨TAbs d b', by simp [pstep, hb'], ?_⟩
    intro f g n T R hn hT hR hs
    obtain ⟨T', hT', rfl⟩ := getTyp_tabs hT
    obtain ⟨R', hR', rfl⟩ := getTyp_tabs hR
    obtain ⟨n0, rfl, hs0⟩ := subCheck_all_same hs
    exact hbad f g n0 T' R' (by omega) hT' hR' hs0
  | Var j, e, eb, h => capturedRedex_bs (Var j) e eb (by simpa only [binderSpine] using h)
  | App a b, e, eb, h => capturedRedex_bs (App a b) e eb (by simpa only [binderSpine] using h)
  | TApp a T, e, eb, h => capturedRedex_bs (TApp a T) e eb (by simpa only [binderSpine] using h)

/-- **BS**: on every valid member of b, P fails on the buggy code. -/
theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro x hv hm hp
  obtain ⟨t', hst, hbad⟩ := binderSpine_bs x.t .Empty .Empty hm
  cases hty : getTyp 40 .Empty x.t with
  | none => simp [Valid, hty] at hv
  | some ty =>
    have hbool : SpecLibSb_subst_abs_no_shift.mtypeCheck (pstep x.t) ty = false := by
      rw [hst]
      simp only [SpecLibSb_subst_abs_no_shift.mtypeCheck, typeCheck]
      cases hR : getTyp 1000 .Empty t' with
      | none => rfl
      | some R =>
        cases hs : subCheck 1000 .Empty R ty with
        | false => simp only [hs]
        | true => exact (hbad 40 1000 1000 ty R (Nat.le_refl _) hty hR hs).elim
    apply hp
    simp only [SpecSb_subst_abs_no_shift.prop_SinglePreserve, hty, hbool]

end SystemF.Claims.subst_abs_no_shift.BS
