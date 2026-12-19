import EtnaLean.SystemF.Claims.tshift_tvar_no_incr.Leaf
/-!
# SystemF/tshift_tvar_no_incr: bug soundness

A member is an outer spine of binders around one type redex `TApp (TAbs B body) S`, whose body
is an inner spine ending in a use of a variable. The proof follows b's own recursion:

* the step reduces only the redex (`pstep_none_of_bodyFails`), to `substTyp body 0 S`;
* the input's type is the outer spine over `tsubst Tb 0 S`, and the reduct's type has the same
  outer and inner skeleton, so the final `subCheck` is a conjunction that reaches the use
  (`spine_fails`, `body_fails`); the subtyping environment there has b's bounds `ib ++ ob`
  up to head constructors (`BndAgree`);
* at the use, the buggy checker reads the annotations and bounds literally (`getVar`,
  `getBound` do not shift), so the reduct's and the input's types there are two leaf maps of the
  same type, and b's failing leaf makes their comparison false (`use_var`, `use_app`,
  `use_tapp`, from `Leaf.lean`); or the reduct does not type-check at all.
-/

namespace SystemF.Claims.tshift_tvar_no_incr
open SystemF Typ Term Env

/-! ## Equations of the buggy step and checker -/

theorem tsubst_all (a b : Typ) (k : Nat) (s : Typ) :
    Sb.tsubst (All a b) k s = All (Sb.tsubst a k s) (Sb.tsubst b (k + 1) s) := by
  simp [Sb_tshift_tvar_no_incr.tsubst, tshift_id, Nat.add_comm]

theorem substTyp_tabs (b : Typ) (u : Term) (k : Nat) (s : Typ) :
    Sb.substTyp (TAbs b u) k s = TAbs (Sb.tsubst b k s) (Sb.substTyp u (k + 1) s) := by
  simp [Sb_tshift_tvar_no_incr.substTyp, tshift_id, Nat.add_comm]

theorem subCheck_arr (n : Nat) (e : Env) (a b c d : Typ) :
    Sb.subCheck (n + 1) e (Arr a b) (Arr c d) = (Sb.subCheck n e c a && Sb.subCheck n e b d) := by
  simp [Sb_tshift_tvar_no_incr.subCheck]

theorem subCheck_all (n : Nat) (e : Env) (a b c d : Typ) :
    Sb.subCheck (n + 1) e (All a b) (All c d) =
      (Sb.subCheck n e c a && Sb.subCheck n (EBound e c) b d) := by
  simp [Sb_tshift_tvar_no_incr.subCheck]

theorem getTyp_var {f : Nat} {e : Env} {j : Nat} {T : Typ} (h : Sb.getTyp f e (Var j) = some T) :
    Sb.getVar e j = some T := by
  simp only [Sb_tshift_tvar_no_incr.getTyp] at h
  split at h
  · exact h
  · cases h

theorem getTyp_abs {f : Nat} {e : Env} {a : Typ} {t : Term} {T : Typ}
    (h : Sb.getTyp f e (Abs a t) = some T) :
    ∃ T1, Sb.getTyp f (EVar e a) t = some T1 ∧ T = Arr a T1 := by
  simp only [Sb_tshift_tvar_no_incr.getTyp] at h
  split at h
  · rename_i T1 h1; exact ⟨T1, h1, (Option.some.inj h).symm⟩
  · cases h

theorem getTyp_tabs {f : Nat} {e : Env} {b : Typ} {t : Term} {T : Typ}
    (h : Sb.getTyp f e (TAbs b t) = some T) :
    ∃ T1, Sb.getTyp f (EBound e b) t = some T1 ∧ T = All b T1 := by
  simp only [Sb_tshift_tvar_no_incr.getTyp] at h
  split at h
  · rename_i T1 h1; exact ⟨T1, h1, (Option.some.inj h).symm⟩
  · cases h

theorem getTyp_app {f : Nat} {e : Env} {t1 t2 : Term} {T : Typ}
    (h : Sb.getTyp f e (App t1 t2) = some T) :
    ∃ T1 A, Sb.getTyp f e t1 = some T1 ∧ Sb.promoteTVar f e T1 = some (Arr A T) := by
  simp only [Sb_tshift_tvar_no_incr.getTyp] at h
  split at h
  · cases h
  · rename_i T1 h1
    split at h
    · rename_i A B hp
      split at h
      · split at h
        · cases h; exact ⟨T1, A, h1, hp⟩
        · cases h
      · cases h
    · cases h

theorem getTyp_tapp {f : Nat} {e : Env} {t : Term} {ty T : Typ}
    (h : Sb.getTyp f e (TApp t ty) = some T) :
    ∃ T1 A B, Sb.getTyp f e t = some T1 ∧ Sb.promoteTVar f e T1 = some (All A B) ∧
      T = Sb.tsubst B 0 ty := by
  simp only [Sb_tshift_tvar_no_incr.getTyp] at h
  split at h
  · rename_i T1 h1
    split at h
    · rename_i A B hp
      split at h
      · cases h; exact ⟨T1, A, B, h1, hp, rfl⟩
      · cases h
    · cases h
  · cases h

theorem promote_nonvar {f : Nat} {e : Env} {ty r : Typ} (hty : ∀ k, ty ≠ TVar k)
    (h : Sb.promoteTVar f e ty = some r) : r = ty := by
  cases f with
  | zero => cases h
  | succ f =>
    rw [Sb_tshift_tvar_no_incr.promoteTVar.eq_3 _ _ _ (by simp)
      (fun _ n _ h' => hty n h')] at h
    split at h
    · cases h
    · exact (Option.some.inj h).symm

theorem promote_tvar {f : Nat} {e : Env} {k : Nat} {r : Typ}
    (h : Sb.promoteTVar f e (TVar k) = some r) :
    ∃ f' b, Sb.getBound e k = some b ∧ Sb.promoteTVar f' e b = some r := by
  cases f with
  | zero => cases h
  | succ f =>
    simp only [Sb_tshift_tvar_no_incr.promoteTVar] at h
    split at h
    · rename_i b hb; exact ⟨f, b, hb, h⟩
    · cases h

/-! ## The step reduces only the redex -/

theorem pstep_none_of_noRedex (u : Term) (h : noRedex u = true) : Sb.pstep u = none := by
  induction u with
  | Var _ => rfl
  | Abs ty b ih =>
    rw [Sb_tshift_tvar_no_incr.pstep.eq_1, ih (by simpa [noRedex] using h)]; rfl
  | TAbs ty b ih =>
    rw [Sb_tshift_tvar_no_incr.pstep.eq_4, ih (by simpa [noRedex] using h)]; rfl
  | App t1 t2 ih1 ih2 =>
    have hne : ∀ a b, t1 ≠ Abs a b := by
      intro a b hab; subst hab; simp [noRedex] at h
    have h12 : noRedex t1 = true ∧ noRedex t2 = true := by
      cases t1 <;> simp_all [noRedex]
    rw [Sb_tshift_tvar_no_incr.pstep.eq_3 _ _ (fun a b hab => hne a b hab), ih1 h12.1, ih2 h12.2]
  | TApp t ty ih =>
    have hne : ∀ a b, t ≠ TAbs a b := by
      intro a b hab; subst hab; simp [noRedex] at h
    have h1 : noRedex t = true := by cases t <;> simp_all [noRedex]
    rw [Sb_tshift_tvar_no_incr.pstep.eq_6 _ _ (fun a b hab => hne a b hab), ih h1]; rfl

theorem pstep_none_of_bodyFails (s : Typ) (gamma ob : List Typ) :
    ∀ (body : Term) ib ctx, bodyFails s gamma ob body ib ctx = true → Sb.pstep body = none := by
  intro body
  induction body with
  | Var _ => intros; rfl
  | Abs a u ih =>
    intro ib ctx h
    rw [Sb_tshift_tvar_no_incr.pstep.eq_1, ih ib _ (by simpa [bodyFails] using h)]; rfl
  | TAbs b u ih =>
    intro ib ctx h
    rw [Sb_tshift_tvar_no_incr.pstep.eq_4, ih _ ctx (by simpa [bodyFails] using h)]; rfl
  | App t1 t2 =>
    intro ib ctx h
    cases t1 with
    | Var j =>
      have hu : noRedex t2 = true := by
        simp only [bodyFails, Bool.and_eq_true] at h; exact h.1
      rw [Sb_tshift_tvar_no_incr.pstep.eq_3 _ _ (fun a b hab => by cases hab),
        pstep_none_of_noRedex t2 hu]
      rfl
    | _ => simp [bodyFails] at h
  | TApp t ty =>
    intro ib ctx h
    cases t with
    | Var j => rw [Sb_tshift_tvar_no_incr.pstep.eq_6 _ _ (fun a b hab => by cases hab)]; rfl
    | _ => simp [bodyFails] at h

/-! ## The use -/

/-- The annotation the reduct reads for a variable of b's `lookupVar`: substituted at its inner
depth `d` if it is bound in the redex body, kept if it is bound in the outer spine. -/
def readR (s : Typ) : Typ × Option Nat → Typ
  | (a, some d) => Sb.tsubst a d s
  | (a, none) => a

theorem readR_eq_lmap (s : Typ) (a : Typ) (dx : Option Nat) :
    ∃ F, readR s (a, dx) = lmap F 0 a := by
  cases dx with
  | some d => exact ⟨sl d s, by simp [readR, tsubst_eq_lmap]⟩
  | none => exact ⟨fun _ n => TVar n, by simp [readR, lmap_tvar]⟩

theorem use_var (s : Typ) (ib ob : List Typ) (dx : Option Nat) (a : Typ) (es : Env) (ns : Nat)
    (h : useFails .var s ib ob dx a = true) (he : BndAgree es (ib ++ ob)) :
    Sb.subCheck ns es (readR s (a, dx)) (Sb.tsubst a ib.length s) = false := by
  cases dx with
  | some d =>
    delta useFails at h
    simp only [useResult, resultFails, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_false, Bool.and_true] at h
    exact fails_inner s d ib.length h.1 _ a es ns h.2 he
  | none =>
    delta useFails at h
    simp only [useResult, resultFails, Bool.or_false] at h
    exact fails_outer s ib.length _ a es ns h he

/-- `promoteTVar` of a type variable whose bound is `bd` (not a variable) returns `bd`. -/
theorem promote_tvar_bound {f : Nat} {e : Env} {k : Nat} {bd r : Typ} (hbd : ∀ j, bd ≠ TVar j)
    (hg : Sb.getBound e k = some bd) (h : Sb.promoteTVar f e (TVar k) = some r) : r = bd := by
  obtain ⟨f', b, hb, hp⟩ := promote_tvar h
  rw [hg, Option.some.injEq] at hb; subst hb
  exact promote_nonvar hbd hp

/-- `x : X` (b's `sCannotBeUsed`): the reduct gives `x` the type `S`, which `promoteTVar` keeps. -/
theorem promote_s {f : Nat} {e : Env} {s r : Typ} (hs : isTVar s = false)
    (h : Sb.promoteTVar f e s = some r) : r = s :=
  promote_nonvar (by intro j hj; subst hj; simp [isTVar] at hs) h

theorem readR_self (s : Typ) (d : Nat) : readR s (TVar d, some d) = s := by
  simp only [readR, tsubst_eq_lmap, lmap]; exact sl_eq s (by omega)

theorem readR_lt (s : Typ) (k d : Nat) (h : k < d) : readR s (TVar k, some d) = TVar k := by
  simp only [readR, tsubst_eq_lmap, lmap]; exact sl_lt s (by omega)

/-- Shared hypotheses on the environments at the use: the input (`ei`) and the reduct (`er`) read
the inner bounds `ib` as written, resp. substituted at their own inner depth. -/
structure BoundsAt (s : Typ) (ib : List Typ) (ei er : Env) : Prop where
  input : ∀ i, i < ib.length → Sb.getBound ei i = ib[i]?
  reduct : ∀ i, i < ib.length →
    Sb.getBound er i = ib[i]?.map (fun b => Sb.tsubst b (ib.length - 1 - i) s)

/-- `x : TVar k` applied, `k` an inner binder with bound `b1 → r` (b's `fromBound`, `app`). -/
theorem app_bound (s : Typ) (ib ob : List Typ) (k : Nat) (dx : Option Nat) (f ng ns : Nat)
    (ei er es : Env) (hB : BoundsAt s ib ei er) (b1 r : Typ) (hkm : k < ib.length)
    (hbd : ib[k]? = some (Arr b1 r))
    (hb : someLeaf (innerLeafFails s (ib.length - 1 - k) ib.length) (ib ++ ob) r true 0 [] = true)
    (hread : readR s (TVar k, dx) = TVar k)
    {A1 A2 C1 C2 : Typ} (hin : Sb.promoteTVar f ei (TVar k) = some (Arr A1 A2))
    (hr : Sb.promoteTVar ng er (readR s (TVar k, dx)) = some (Arr C1 C2))
    (he : BndAgree es (ib ++ ob)) :
    Sb.subCheck ns es C2 (Sb.tsubst A2 ib.length s) = false := by
  have hA := promote_tvar_bound (bd := Arr b1 r) (by simp) (by rw [hB.input k hkm, hbd]) hin
  simp only [Arr.injEq] at hA; rw [hA.2]
  rw [hread] at hr
  have hC := promote_tvar_bound
    (bd := Arr (Sb.tsubst b1 (ib.length - 1 - k) s) (Sb.tsubst r (ib.length - 1 - k) s))
    (by simp) (by rw [hB.reduct k hkm, hbd]; rfl) hr
  simp only [Arr.injEq] at hC; rw [hC.2]
  exact fails_inner s (ib.length - 1 - k) ib.length (by omega) _ r es ns hb he

/-- `x : TVar k` instantiated, `k` an inner binder with bound `∀ b1. r` (b's `fromBound`,
`tapp`). -/
theorem tapp_bound (s : Typ) (hs : closedTyp s 0 = true) (ib ob : List Typ) (k : Nat)
    (dx : Option Nat) (f ng ns : Nat) (ei er es : Env) (hB : BoundsAt s ib ei er) (ty2 ty2' : Typ)
    (b1 r : Typ) (hkm : k < ib.length) (hbd : ib[k]? = some (All b1 r))
    (hb : someLeaf (outsideQuantifier (innerLeafFails s (ib.length - 1 - k) ib.length)) (ib ++ ob)
      r true 0 [] = true)
    (hread : readR s (TVar k, dx) = TVar k)
    {A1 A2 C1 C2 : Typ} (hin : Sb.promoteTVar f ei (TVar k) = some (All A1 A2))
    (hr : Sb.promoteTVar ng er (readR s (TVar k, dx)) = some (All C1 C2))
    (he : BndAgree es (ib ++ ob)) :
    Sb.subCheck ns es (Sb.tsubst C2 0 ty2') (Sb.tsubst (Sb.tsubst A2 0 ty2) ib.length s)
      = false := by
  have hA := promote_tvar_bound (bd := All b1 r) (by simp) (by rw [hB.input k hkm, hbd]) hin
  simp only [All.injEq] at hA; rw [hA.2]
  rw [hread] at hr
  have hC := promote_tvar_bound
    (bd := All (Sb.tsubst b1 (ib.length - 1 - k) s) (Sb.tsubst r (ib.length - 1 - k + 1) s))
    (by simp) (by rw [hB.reduct k hkm, hbd]; simp [tsubst_all]) hr
  simp only [All.injEq] at hC; rw [hC.2]
  exact fails_inner_tapp s hs (ib.length - 1 - k) ib.length (by omega) _ r ty2' ty2 es ns hb he

theorem use_app (s : Typ) (ib ob : List Typ) (dx : Option Nat) (a : Typ) (f ng ns : Nat)
    (ei er es : Env) (h : useFails .app s ib ob dx a = true) (hB : BoundsAt s ib ei er)
    {A1 A2 C1 C2 : Typ} (hin : Sb.promoteTVar f ei a = some (Arr A1 A2))
    (hr : Sb.promoteTVar ng er (readR s (a, dx)) = some (Arr C1 C2))
    (he : BndAgree es (ib ++ ob)) :
    Sb.subCheck ns es C2 (Sb.tsubst A2 ib.length s) = false := by
  cases a with
  | Top => delta useFails at h; cases dx <;> simp [useResult] at h
  | All _ _ => delta useFails at h; cases dx <;> simp [useResult] at h
  | Arr a1 r =>
    have hA := promote_nonvar (by simp) hin
    simp only [Arr.injEq] at hA; rw [hA.2]
    cases dx with
    | some d =>
      have hC := promote_nonvar (by simp [readR, tsubst_eq_lmap, lmap]) hr
      simp only [readR, tsubst_eq_lmap, lmap, Arr.injEq] at hC; rw [hC.2]
      delta useFails at h
      simp only [useResult, resultFails, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        Bool.false_eq_true, or_false, and_true] at h
      have := fails_inner s d ib.length h.1 _ r es ns h.2 he
      rwa [tsubst_eq_lmap] at this
    | none =>
      have hC := promote_nonvar (by simp [readR]) hr
      simp only [readR, Arr.injEq] at hC; rw [hC.2]
      delta useFails at h
      simp only [useResult, resultFails, Bool.or_eq_true, Bool.false_eq_true, or_false] at h
      exact fails_outer s ib.length _ r es ns h he
  | TVar k =>
    cases hbd : ib[k]? with
    | none =>
      delta useFails at h
      cases dx with
      | none => simp [hbd, useResult] at h
      | some d =>
        simp [hbd, useResult] at h
        obtain ⟨⟨⟨-, rfl⟩, hs⟩, hsu⟩ := h
        rw [readR_self] at hr
        have := promote_s hs hr; subst this; simp at hsu
    | some bd =>
      cases bd with
      | Arr b1 r =>
        delta useFails at h
        cases dx with
        | none =>
          simp [hbd, useResult, resultFails] at h
          exact app_bound s ib ob k none f ng ns ei er es hB b1 r h.1 hbd h.2 rfl hin hr he
        | some d =>
          simp [hbd, useResult, resultFails] at h
          rcases h with ⟨⟨hkm, hkd⟩, hb⟩ | ⟨⟨⟨-, rfl⟩, hs⟩, hsu⟩
          · exact app_bound s ib ob k (some d) f ng ns ei er es hB b1 r hkm hbd hb
              (readR_lt s k d hkd) hin hr he
          · rw [readR_self] at hr
            have := promote_s hs hr; subst this; simp at hsu
      | _ =>
        delta useFails at h
        cases dx with
        | none => simp [hbd, useResult] at h
        | some d =>
          simp [hbd, useResult] at h
          obtain ⟨⟨⟨-, rfl⟩, hs⟩, hsu⟩ := h
          rw [readR_self] at hr
          have := promote_s hs hr; subst this; simp at hsu

theorem use_tapp (s : Typ) (ib ob : List Typ) (dx : Option Nat) (a : Typ) (f ng ns : Nat)
    (ei er es : Env) (ty2 ty2' : Typ) (h : useFails .tapp s ib ob dx a = true)
    (hB : BoundsAt s ib ei er)
    {A1 A2 C1 C2 : Typ} (hin : Sb.promoteTVar f ei a = some (All A1 A2))
    (hr : Sb.promoteTVar ng er (readR s (a, dx)) = some (All C1 C2))
    (he : BndAgree es (ib ++ ob)) :
    Sb.subCheck ns es (Sb.tsubst C2 0 ty2') (Sb.tsubst (Sb.tsubst A2 0 ty2) ib.length s)
      = false := by
  cases a with
  | Top => delta useFails at h; cases dx <;> simp [useResult] at h
  | Arr _ _ => delta useFails at h; cases dx <;> simp [useResult] at h
  | All a1 r =>
    have hA := promote_nonvar (by simp) hin
    simp only [All.injEq] at hA; rw [hA.2]
    cases dx with
    | some d =>
      have hC := promote_nonvar (by simp [readR, tsubst_all]) hr
      simp only [readR, tsubst_all, All.injEq] at hC; rw [hC.2]
      delta useFails at h
      simp only [useResult, resultFails, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        Bool.false_eq_true, or_false] at h
      exact fails_inner_tapp s h.1.2 d ib.length h.1.1 _ r ty2' ty2 es ns h.2 he
    | none =>
      have hC := promote_nonvar (by simp [readR]) hr
      simp only [readR, All.injEq] at hC; rw [hC.2]
      delta useFails at h
      simp only [useResult, resultFails, Bool.or_eq_true, Bool.false_eq_true, or_false] at h
      exact fails_outer_tapp s ib.length _ r ty2' ty2 es ns h he
  | TVar k =>
    cases hbd : ib[k]? with
    | none =>
      delta useFails at h
      cases dx with
      | none => simp [hbd, useResult] at h
      | some d =>
        simp [hbd, useResult] at h
        obtain ⟨⟨⟨-, rfl⟩, hs⟩, hsu⟩ := h
        rw [readR_self] at hr
        have := promote_s hs hr; subst this; simp at hsu
    | some bd =>
      cases bd with
      | All b1 r =>
        delta useFails at h
        cases dx with
        | none =>
          simp [hbd, useResult, resultFails] at h
          exact tapp_bound s h.1.2 ib ob k none f ng ns ei er es hB ty2 ty2' b1 r h.1.1 hbd h.2
            rfl hin hr he
        | some d =>
          simp [hbd, useResult, resultFails] at h
          rcases h with ⟨⟨⟨hkm, hkd⟩, hs⟩, hb⟩ | ⟨⟨⟨-, rfl⟩, hs⟩, hsu⟩
          · exact tapp_bound s hs ib ob k (some d) f ng ns ei er es hB ty2 ty2' b1 r hkm hbd hb
              (readR_lt s k d hkd) hin hr he
          · rw [readR_self] at hr
            have := promote_s hs hr; subst this; simp at hsu
      | _ =>
        delta useFails at h
        cases dx with
        | none => simp [hbd, useResult] at h
        | some d =>
          simp [hbd, useResult] at h
          obtain ⟨⟨⟨-, rfl⟩, hs⟩, hsu⟩ := h
          rw [readR_self] at hr
          have := promote_s hs hr; subst this; simp at hsu

/-! ## The inner spine -/

theorem lookupVar_cons_zero (gamma : List Typ) (a : Typ) (k : Nat) (ctx : List (Typ × Nat)) :
    lookupVar gamma ((a, k) :: ctx) 0 = some (a, some k) := rfl

theorem lookupVar_cons_succ (gamma : List Typ) (p : Typ × Nat) (ctx : List (Typ × Nat))
    (j : Nat) : lookupVar gamma (p :: ctx) (j + 1) = lookupVar gamma ctx j := by
  simp [lookupVar, Nat.add_sub_add_right]

theorem lookupVar_nil (gamma : List Typ) (j : Nat) :
    lookupVar gamma [] j = gamma[j]?.map (fun a => (a, none)) := by
  simp [lookupVar]

/-- The environments of the inner spine walk: the input (`ei`, under the redex's `TAbs`) and the
reduct (`er`, without it) read the variables of b's `lookupVar` and the inner bounds `ib`. -/
structure InnerEnv (s : Typ) (gamma ib : List Typ) (ctx : List (Typ × Nat)) (ei er : Env) :
    Prop where
  var_in : ∀ j, Sb.getVar ei j = (lookupVar gamma ctx j).map Prod.fst
  var_r : ∀ j, Sb.getVar er j = (lookupVar gamma ctx j).map (readR s)
  bounds : BoundsAt s ib ei er

theorem InnerEnv.abs {s : Typ} {gamma ib : List Typ} {ctx : List (Typ × Nat)} {ei er : Env}
    (h : InnerEnv s gamma ib ctx ei er) (a : Typ) :
    InnerEnv s gamma ib ((a, ib.length) :: ctx) (EVar ei a) (EVar er (Sb.tsubst a ib.length s)) where
  var_in j := by
    cases j with
    | zero => rfl
    | succ j => rw [getVar_evar_succ, lookupVar_cons_succ, h.var_in]
  var_r j := by
    cases j with
    | zero => rfl
    | succ j => rw [getVar_evar_succ, lookupVar_cons_succ, h.var_r]
  bounds := ⟨fun i hi => by rw [getBound_evar, h.bounds.input i hi],
    fun i hi => by rw [getBound_evar, h.bounds.reduct i hi]⟩

theorem InnerEnv.tabs {s : Typ} {gamma ib : List Typ} {ctx : List (Typ × Nat)} {ei er : Env}
    (h : InnerEnv s gamma ib ctx ei er) (b : Typ) :
    InnerEnv s gamma (b :: ib) ctx (EBound ei b) (EBound er (Sb.tsubst b ib.length s)) where
  var_in j := by rw [getVar_ebound, h.var_in]
  var_r j := by rw [getVar_ebound, h.var_r]
  bounds := by
    constructor
    · intro i hi
      cases i with
      | zero => rw [getBound_ebound_zero]; rfl
      | succ i =>
        rw [getBound_ebound_succ, h.bounds.input i (by simp at hi; omega)]; rfl
    · intro i hi
      cases i with
      | zero => rw [getBound_ebound_zero]; simp
      | succ i =>
        have hk : (b :: ib).length - 1 - (i + 1) = ib.length - 1 - i := by simp; omega
        rw [getBound_ebound_succ, h.bounds.reduct i (by simp at hi; omega), hk]; rfl

/-- The redex body: the reduct's type compared with the input's (`tsubst Tb k S`, `k` the inner
depth) fails, at every fuel. -/
theorem body_fails (s : Typ) (gamma ob : List Typ) (f : Nat) :
    ∀ (body : Term) ib ctx ei er es, bodyFails s gamma ob body ib ctx = true →
      InnerEnv s gamma ib ctx ei er → BndAgree es (ib ++ ob) →
      ∀ Tb, Sb.getTyp f ei body = some Tb →
      ∀ ng ns ty', Sb.getTyp ng er (Sb.substTyp body ib.length s) = some ty' →
        Sb.subCheck ns es ty' (Sb.tsubst Tb ib.length s) = false := by
  intro body
  induction body with
  | Var j =>
    intro ib ctx ei er es h hE he Tb hT ng ns ty' hty
    simp only [bodyFails] at h
    cases hl : lookupVar gamma ctx j with
    | none => simp [hl] at h
    | some p =>
      obtain ⟨a, dx⟩ := p
      simp only [hl] at h
      have h1 := getTyp_var hT
      rw [hE.var_in, hl] at h1
      have h2 := getTyp_var hty
      rw [hE.var_r, hl] at h2
      simp only [Option.map_some, Option.some.injEq] at h1 h2
      rw [← h1, ← h2]
      exact use_var s ib ob dx a es ns h he
  | Abs a u ih =>
    intro ib ctx ei er es h hE he Tb hT ng ns ty' hty
    simp only [bodyFails] at h
    obtain ⟨Tb1, hT1, rfl⟩ := getTyp_abs hT
    obtain ⟨ty1, hty1, rfl⟩ := getTyp_abs hty
    cases ns with
    | zero => rfl
    | succ ns =>
      have := ih ib _ _ _ es h (hE.abs a) he Tb1 hT1 ng ns ty1 hty1
      simp [Sb_tshift_tvar_no_incr.tsubst, subCheck_arr, this]
  | TAbs b u ih =>
    intro ib ctx ei er es h hE he Tb hT ng ns ty' hty
    simp only [bodyFails] at h
    obtain ⟨Tb1, hT1, rfl⟩ := getTyp_tabs hT
    rw [substTyp_tabs] at hty
    obtain ⟨ty1, hty1, rfl⟩ := getTyp_tabs hty
    cases ns with
    | zero => rfl
    | succ ns =>
      have he' : BndAgree (EBound es (Sb.tsubst b ib.length s)) (b :: ib ++ ob) :=
        he.cons b _ (by rw [tsubst_eq_lmap]; exact boundClash_lmap _ 0 b)
      have := ih (b :: ib) ctx _ _ _ h (hE.tabs b) he' Tb1 hT1 ng ns ty1 hty1
      simp only [List.length_cons] at this
      rw [tsubst_all, subCheck_all, this, Bool.and_false]
  | App t1 u =>
    intro ib ctx ei er es h hE he Tb hT ng ns ty' hty
    cases t1 with
    | Var j =>
      simp only [bodyFails, Bool.and_eq_true] at h
      cases hl : lookupVar gamma ctx j with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨a, dx⟩ := p
        simp only [hl] at h
        obtain ⟨T1, A1, hT1, hp⟩ := getTyp_app hT
        have h1 := getTyp_var hT1
        rw [hE.var_in, hl] at h1
        simp only [Option.map_some, Option.some.injEq] at h1
        rw [← h1] at hp
        obtain ⟨T2, C1, hT2, hq⟩ := getTyp_app (show Sb.getTyp ng er (App (Var j)
          (Sb.substTyp u ib.length s)) = some ty' from hty)
        have h2 := getTyp_var hT2
        rw [hE.var_r, hl] at h2
        simp only [Option.map_some, Option.some.injEq] at h2
        rw [← h2] at hq
        exact use_app s ib ob dx a f ng ns ei er es h.2 hE.bounds hp hq he
    | _ => simp [bodyFails] at h
  | TApp t ty2 =>
    intro ib ctx ei er es h hE he Tb hT ng ns ty' hty
    cases t with
    | Var j =>
      simp only [bodyFails] at h
      cases hl : lookupVar gamma ctx j with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨a, dx⟩ := p
        simp only [hl] at h
        obtain ⟨T1, A1, B1, hT1, hp, rfl⟩ := getTyp_tapp hT
        have h1 := getTyp_var hT1
        rw [hE.var_in, hl] at h1
        simp only [Option.map_some, Option.some.injEq] at h1
        rw [← h1] at hp
        obtain ⟨T2, C1, C2, hT2, hq, rfl⟩ := getTyp_tapp (show Sb.getTyp ng er (TApp (Var j)
          (Sb.tsubst ty2 ib.length s)) = some ty' from hty)
        have h2 := getTyp_var hT2
        rw [hE.var_r, hl] at h2
        simp only [Option.map_some, Option.some.injEq] at h2
        rw [← h2] at hq
        exact use_tapp s ib ob dx a f ng ns ei er es ty2 _ h hE.bounds hp hq he
    | _ => simp [bodyFails] at h

/-! ## The outer spine -/

theorem spine_fails (f : Nat) : ∀ (t : Term) gamma ob e es, spineFails t gamma ob = true →
    (∀ j, Sb.getVar e j = gamma[j]?) → BndAgree es ob →
    ∀ T, Sb.getTyp f e t = some T → ∃ t', Sb.pstep t = some t' ∧
      ∀ ng ns ty', Sb.getTyp ng e t' = some ty' → Sb.subCheck ns es ty' T = false := by
  intro t
  induction t with
  | Abs a t ih =>
    intro gamma ob e es h hv he T hT
    simp only [spineFails] at h
    obtain ⟨T1, hT1, rfl⟩ := getTyp_abs hT
    have hv' : ∀ j, Sb.getVar (EVar e a) j = (a :: gamma)[j]? := by
      intro j; cases j with
      | zero => rfl
      | succ j => rw [getVar_evar_succ, hv]; rfl
    obtain ⟨t1, hs1, hf1⟩ := ih (a :: gamma) ob (EVar e a) es h hv' he T1 hT1
    refine ⟨Abs a t1, by rw [Sb_tshift_tvar_no_incr.pstep.eq_1, hs1]; rfl, ?_⟩
    intro ng ns ty' hty
    obtain ⟨ty1, hty1, rfl⟩ := getTyp_abs hty
    cases ns with
    | zero => rfl
    | succ ns => rw [subCheck_arr, hf1 ng ns ty1 hty1, Bool.and_false]
  | TAbs b t ih =>
    intro gamma ob e es h hv he T hT
    simp only [spineFails] at h
    obtain ⟨T1, hT1, rfl⟩ := getTyp_tabs hT
    have hv' : ∀ j, Sb.getVar (EBound e b) j = gamma[j]? := fun j => by rw [getVar_ebound, hv]
    obtain ⟨t1, hs1, hf1⟩ :=
      ih gamma (b :: ob) (EBound e b) (EBound es b) h hv' (he.cons b b fun _ h => h) T1 hT1
    refine ⟨TAbs b t1, by rw [Sb_tshift_tvar_no_incr.pstep.eq_4, hs1]; rfl, ?_⟩
    intro ng ns ty' hty
    obtain ⟨ty1, hty1, rfl⟩ := getTyp_tabs hty
    cases ns with
    | zero => rfl
    | succ ns => rw [subCheck_all, hf1 ng ns ty1 hty1, Bool.and_false]
  | TApp t1 s =>
    intro gamma ob e es h hv he T hT
    cases t1 with
    | TAbs B body =>
      simp only [spineFails] at h
      obtain ⟨T1, A, Bt, hT1, hp, rfl⟩ := getTyp_tapp hT
      obtain ⟨Tb, hTb, rfl⟩ := getTyp_tabs hT1
      have hA := promote_nonvar (by simp) hp
      simp only [All.injEq] at hA; rw [hA.2]
      refine ⟨Sb.substTyp body 0 s, ?_, ?_⟩
      · rw [Sb_tshift_tvar_no_incr.pstep.eq_5, pstep_none_of_bodyFails s gamma ob body [] [] h]
        rfl
      · intro ng ns ty' hty
        have hE : InnerEnv s gamma [] [] (EBound e B) e :=
          { var_in := fun j => by rw [getVar_ebound, hv, lookupVar_nil]; cases gamma[j]? <;> rfl
            var_r := fun j => by rw [hv, lookupVar_nil]; cases gamma[j]? <;> rfl
            bounds := ⟨fun i hi => by simp at hi, fun i hi => by simp at hi⟩ }
        exact body_fails s gamma ob f body [] [] (EBound e B) e es h hE (by simpa using he)
          Tb hTb ng ns ty' hty
    | _ => simp [spineFails] at h
  | _ => intro gamma ob e es h; simp [spineFails] at h

/-! ## Bug soundness -/

/-- **BS**: on a valid member, P (on the buggy code) fails. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hv
  obtain ⟨t', hst, hfail⟩ := spine_fails 40 x.t [] [] .Empty .Empty hm
    (fun j => by simp; rfl) BndAgree.empty T hT
  intro hP
  apply hP
  simp only [SpecSb_tshift_tvar_no_incr.prop_SinglePreserve, hT, hst,
    SpecLibSb_tshift_tvar_no_incr.mtypeCheck, Sb_tshift_tvar_no_incr.typeCheck]
  split
  · rename_i ty' hty'; rw [hfail 1000 1000 ty' hty']
  · rfl

end SystemF.Claims.tshift_tvar_no_incr
