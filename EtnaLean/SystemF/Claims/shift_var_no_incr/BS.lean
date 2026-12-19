import EtnaLean.SystemF.Claims.shift_var_no_incr.Pred
/-!
# SystemF/shift_var_no_incr: bug soundness

Over the buggy code only (`SystemF.Sb_shift_var_no_incr`, its own checker), no `Lib` theorems.

The buggy `shift` is the identity on terms (`shift_id`), so `subst` puts the argument under the
body's binders without renumbering its free variables. For a member of b, the reduct produced by
`pstep` is rejected by the buggy checker at *every* fuel (`member_reduct_rejected`):

* class A (`wrongTypeUse`): whenever both the input and the reduct are typed, their types are the
  same `Arr` / `All` wrapper around two types whose heads clash (`Clash`), so `subCheck` is
  `false` at every fuel (`Clash.subCheck_false`);
* class B (`illTypedUse`): the reduct is untypable at every fuel, because some variable, read in
  the use site's environment, heads an application its type head cannot support
  (`argHeadBad_getTyp_none`, `bodyUseBad_getTyp_none`), and `getTyp` propagates `none` upwards.

Environments are related to the blind predicate's binder lists by `termAnns` (the `Abs`
annotations of an environment, innermost first); `getVar` returns a `tshift` iterate of the entry,
which has the same head (`getVar_headOf`).
-/

namespace SystemF.Claims.shift_var_no_incr
open SystemF Typ Term Env SystemF.Sb_shift_var_no_incr

/-! ## The buggy step -/

theorem shift_id (x : Int) (t : Term) : shift x t = t := by
  induction t generalizing x <;> simp [shift, *]

theorem noRedex_app {t u : Term} (hna : ∀ a b, t ≠ Abs a b) :
    noRedex (App t u) = (noRedex t && noRedex u) := by
  cases t with
  | Abs a b => exact absurd rfl (hna a b)
  | _ => rfl

theorem noRedex_tapp {t : Term} {T : Typ} (hna : ∀ a b, t ≠ TAbs a b) :
    noRedex (TApp t T) = noRedex t := by
  cases t with
  | TAbs a b => exact absurd rfl (hna a b)
  | _ => rfl

theorem pstep_none_of_noRedex : ∀ t : Term, noRedex t = true → pstep t = none
  | Var _, _ => rfl
  | Abs _ t, h => by
    simp only [noRedex] at h
    simp [pstep, pstep_none_of_noRedex t h]
  | App (Abs _ _) _, h => by simp [noRedex] at h
  | App (Var n) u, h | App (App t1 t2) u, h | App (TAbs t1 t2) u, h | App (TApp t1 t2) u, h => by
    rw [noRedex_app (by simp), Bool.and_eq_true] at h
    rw [pstep.eq_3 _ _ (by simp), pstep_none_of_noRedex _ h.1, pstep_none_of_noRedex u h.2]
  | TAbs _ t, h => by
    simp only [noRedex] at h
    simp [pstep, pstep_none_of_noRedex t h]
  | TApp (TAbs _ _) _, h => by simp [noRedex] at h
  | TApp (Var n) T, h | TApp (Abs t1 t2) T, h | TApp (App t1 t2) T, h | TApp (TApp t1 t2) T, h => by
    rw [noRedex_tapp (by simp)] at h
    rw [pstep.eq_6 _ _ (by simp), pstep_none_of_noRedex _ h]
    rfl

theorem pstep_app_left {t u t' : Term} (hna : ∀ a b, t ≠ Abs a b) (h : pstep t = some t') :
    pstep (App t u) = some (App t' (fromMaybe u (pstep u))) := by
  rw [pstep.eq_3 _ _ (fun a b hab => hna a b hab), h]
  cases pstep u <;> rfl

theorem pstep_app_right {t u u' : Term} (hna : ∀ a b, t ≠ Abs a b) (h : pstep u = some u') :
    pstep (App t u) = some (App (fromMaybe t (pstep t)) u') := by
  rw [pstep.eq_3 _ _ (fun a b hab => hna a b hab), h]
  cases pstep t <;> rfl

theorem pstep_tapp {t t' : Term} {T : Typ} (hna : ∀ a b, t ≠ TAbs a b) (h : pstep t = some t') :
    pstep (TApp t T) = some (TApp t' T) := by
  rw [pstep.eq_6 _ _ (fun a b hab => hna a b hab), h]
  rfl

theorem pstep_abs {T : Typ} {t t' : Term} (h : pstep t = some t') :
    pstep (Abs T t) = some (Abs T t') := by
  simp [pstep, h]

theorem pstep_tabs {T : Typ} {t t' : Term} (h : pstep t = some t') :
    pstep (TAbs T t) = some (TAbs T t') := by
  simp [pstep, h]

/-! ## Heads of types and binder lists of environments -/

/-- The head constructor of a type (its arguments erased). -/
def headOf : Typ → Typ
  | Top => Top
  | TVar _ => TVar 0
  | Arr _ _ => Arr Top Top
  | All _ _ => All Top Top

theorem headOf_tshift (x : Nat) (T : Typ) : headOf (tshift x T) = headOf T := by
  cases T with
  | TVar y => simp only [tshift]; split <;> rfl
  | _ => rfl

theorem headClash_headOf (B A : Typ) : headClash B A = headClash (headOf B) (headOf A) := by
  cases B <;> cases A <;> rfl

theorem notAppHead_headOf (T : Typ) : notAppHead (some T) = notAppHead (some (headOf T)) := by
  cases T <;> rfl

theorem notTAppHead_headOf (T : Typ) : notTAppHead (some T) = notTAppHead (some (headOf T)) := by
  cases T <;> rfl

/-- The annotations of the term variables of an environment, innermost first. -/
def termAnns : Env → List Typ
  | .Empty => []
  | EVar e T => T :: termAnns e
  | EBound e _ => termAnns e

theorem getVar_headOf : ∀ (e : Env) (i : Nat) (T B : Typ),
    getVar e i = some T → (termAnns e)[i]? = some B → headOf T = headOf B
  | .Empty, _, _, _, h, _ => by simp [getVar] at h
  | EVar e A, 0, T, B, h, hB => by
    simp only [getVar, Option.some.injEq] at h
    simp only [termAnns, List.getElem?_cons_zero, Option.some.injEq] at hB
    rw [← h, hB]
  | EVar e A, i + 1, T, B, h, hB => by
    simp only [getVar, Nat.add_sub_cancel] at h
    simp only [termAnns, List.getElem?_cons_succ] at hB
    exact getVar_headOf e i T B h hB
  | EBound e A, i, T, B, h, hB => by
    simp only [getVar] at h
    simp only [termAnns] at hB
    cases hv : getVar e i with
    | none => rw [hv] at h; cases h
    | some U =>
      rw [hv] at h
      simp only [Option.some.injEq] at h
      rw [← h, headOf_tshift]
      exact getVar_headOf e i U B hv hB

/-! ## Inversion and `none`-propagation for `getTyp` -/

theorem getTyp_var_some {f : Nat} {e : Env} {i : Nat} {T : Typ} (h : getTyp f e (Var i) = some T) :
    getVar e i = some T := by
  simp only [getTyp] at h
  split at h
  · exact h
  · cases h

theorem getTyp_abs_some {f : Nat} {e : Env} {C : Typ} {t : Term} {X : Typ}
    (h : getTyp f e (Abs C t) = some X) : ∃ X', getTyp f (EVar e C) t = some X' ∧ X = Arr C X' := by
  simp only [getTyp] at h
  cases h' : getTyp f (EVar e C) t with
  | none => rw [h'] at h; cases h
  | some X' => rw [h'] at h; simp only [Option.some.injEq] at h; exact ⟨X', rfl, h.symm⟩

theorem getTyp_tabs_some {f : Nat} {e : Env} {C : Typ} {t : Term} {X : Typ}
    (h : getTyp f e (TAbs C t) = some X) :
    ∃ X', getTyp f (EBound e C) t = some X' ∧ X = All C X' := by
  simp only [getTyp] at h
  cases h' : getTyp f (EBound e C) t with
  | none => rw [h'] at h; cases h
  | some X' => rw [h'] at h; simp only [Option.some.injEq] at h; exact ⟨X', rfl, h.symm⟩

theorem getTyp_abs_none {f : Nat} {e : Env} {C : Typ} {t : Term}
    (h : getTyp f (EVar e C) t = none) : getTyp f e (Abs C t) = none := by
  simp [getTyp, h]

theorem getTyp_tabs_none {f : Nat} {e : Env} {C : Typ} {t : Term}
    (h : getTyp f (EBound e C) t = none) : getTyp f e (TAbs C t) = none := by
  simp [getTyp, h]

theorem getTyp_app_none_left {f : Nat} {e : Env} {t u : Term} (h : getTyp f e t = none) :
    getTyp f e (App t u) = none := by
  simp [getTyp, h]

theorem getTyp_app_none_right {f : Nat} {e : Env} {t u : Term} (h : getTyp f e u = none) :
    getTyp f e (App t u) = none := by
  simp only [getTyp]
  split
  · rfl
  · split
    · rw [h]
    · rfl

theorem getTyp_tapp_none_left {f : Nat} {e : Env} {t : Term} {T : Typ} (h : getTyp f e t = none) :
    getTyp f e (TApp t T) = none := by
  simp [getTyp, h]

/-- A non-variable type promotes to itself (or fails). -/
theorem promoteTVar_nonvar (f : Nat) (e : Env) (T : Typ) (h : ∀ n, T ≠ TVar n) :
    promoteTVar f e T = none ∨ promoteTVar f e T = some T := by
  cases f with
  | zero => left; rfl
  | succ f =>
    cases T with
    | TVar n => exact absurd rfl (h n)
    | _ => simp only [promoteTVar]; split <;> simp

/-- An application whose head is a variable of `Top` / `∀` type is untypable. -/
theorem getTyp_app_var_none {f : Nat} {e : Env} {j : Nat} {u : Term} {B : Typ}
    (hB : (termAnns e)[j]? = some B) (hbad : notAppHead (some B) = true) :
    getTyp f e (App (Var j) u) = none := by
  cases hv : getTyp f e (Var j) with
  | none => exact getTyp_app_none_left hv
  | some T =>
    have hT : notAppHead (some T) = true := by
      rw [notAppHead_headOf, getVar_headOf e j T B (getTyp_var_some hv) hB, ← notAppHead_headOf]
      exact hbad
    have hnv : ∀ n, T ≠ TVar n := by intro n hn; subst hn; simp [notAppHead] at hT
    simp only [getTyp] at hv ⊢
    rw [hv]
    dsimp only
    rcases promoteTVar_nonvar f e T hnv with hp | hp <;> rw [hp]
    cases T <;> simp_all [notAppHead]

/-- A type application whose head is a variable of `Top` / `→` type is untypable. -/
theorem getTyp_tapp_var_none {f : Nat} {e : Env} {j : Nat} {U B : Typ}
    (hB : (termAnns e)[j]? = some B) (hbad : notTAppHead (some B) = true) :
    getTyp f e (TApp (Var j) U) = none := by
  cases hv : getTyp f e (Var j) with
  | none => exact getTyp_tapp_none_left hv
  | some T =>
    have hT : notTAppHead (some T) = true := by
      rw [notTAppHead_headOf, getVar_headOf e j T B (getTyp_var_some hv) hB, ← notTAppHead_headOf]
      exact hbad
    have hnv : ∀ n, T ≠ TVar n := by intro n hn; subst hn; simp [notTAppHead] at hT
    simp only [getTyp] at hv ⊢
    rw [hv]
    dsimp only
    rcases promoteTVar_nonvar f e T hnv with hp | hp <;> rw [hp]
    cases T <;> simp_all [notTAppHead]

/-! ## Class B: the reduct is untypable -/

/-! Equations for the predicate's catch-all clauses (a head that is not a variable, resp. not an
abstraction), and for the term operations on applications. -/

theorem argHeadBad_app {L : List Typ} {n : Nat} {t u : Term} (hnv : ∀ i, t ≠ Var i) :
    argHeadBad L n (App t u) = (argHeadBad L n t || argHeadBad L n u) := by
  cases t with
  | Var i => exact absurd rfl (hnv i)
  | _ => rfl

theorem argHeadBad_tapp {L : List Typ} {n : Nat} {t : Term} {T : Typ} (hnv : ∀ i, t ≠ Var i) :
    argHeadBad L n (TApp t T) = argHeadBad L n t := by
  cases t with
  | Var i => exact absurd rfl (hnv i)
  | _ => rfl

theorem bodyUseBad_app {ctx : List Typ} {arg : Term} {bs : List Typ} {d : Nat} {t u : Term}
    (hnv : ∀ i, t ≠ Var i) :
    bodyUseBad ctx arg bs d (App t u) = (bodyUseBad ctx arg bs d t || bodyUseBad ctx arg bs d u) := by
  cases t with
  | Var i => exact absurd rfl (hnv i)
  | _ => rfl

theorem bodyUseBad_tapp {ctx : List Typ} {arg : Term} {bs : List Typ} {d : Nat} {t : Term} {T : Typ}
    (hnv : ∀ i, t ≠ Var i) : bodyUseBad ctx arg bs d (TApp t T) = bodyUseBad ctx arg bs d t := by
  cases t with
  | Var i => exact absurd rfl (hnv i)
  | _ => rfl

theorem illTypedUse_app {ctx : List Typ} {t u : Term} (hna : ∀ a b, t ≠ Abs a b) :
    illTypedUse ctx (App t u) =
      ((illTypedUse ctx t && noRedex u) || (noRedex t && illTypedUse ctx u)) := by
  cases t with
  | Abs a b => exact absurd rfl (hna a b)
  | _ => rfl

theorem illTypedUse_tapp {ctx : List Typ} {t : Term} {T : Typ} (hna : ∀ a b, t ≠ TAbs a b) :
    illTypedUse ctx (TApp t T) = illTypedUse ctx t := by
  cases t with
  | TAbs a b => exact absurd rfl (hna a b)
  | _ => rfl

theorem shiftTyp_app (c : Nat) (t u : Term) :
    shiftTyp c (App t u) = App (shiftTyp c t) (shiftTyp c u) := rfl

theorem shiftTyp_tapp (c : Nat) (t : Term) (T : Typ) :
    shiftTyp c (TApp t T) = TApp (shiftTyp c t) (tshift c T) := rfl

theorem shiftTyp_ne_var {c : Nat} {t : Term} (h : ∀ i, t ≠ Var i) : ∀ i, shiftTyp c t ≠ Var i := by
  cases t with
  | Var i => exact absurd rfl (h i)
  | _ => intro i hi; simp [shiftTyp] at hi

theorem subst_app (t u : Term) (x : Nat) (a : Term) :
    subst (App t u) x a = App (subst t x a) (subst u x a) := rfl

theorem subst_tapp (t : Term) (T : Typ) (x : Nat) (a : Term) :
    subst (TApp t T) x a = TApp (subst t x a) T := rfl

theorem subst_var_self (d : Nat) (a : Term) : subst (Var d) d a = a := by
  simp [subst]

theorem argHeadBad_shiftTyp (L : List Typ) : ∀ (a : Term) (n c : Nat),
    argHeadBad L n (shiftTyp c a) = argHeadBad L n a
  | Var _, _, _ => rfl
  | Abs _ t, n, c => by simp [shiftTyp, argHeadBad, argHeadBad_shiftTyp L t]
  | App (Var i) u, n, c => by simp [shiftTyp, argHeadBad, argHeadBad_shiftTyp L u]
  | App (Abs t1 t2) u, n, c | App (App t1 t2) u, n, c | App (TAbs t1 t2) u, n, c
  | App (TApp t1 t2) u, n, c => by
    rw [shiftTyp_app, argHeadBad_app (shiftTyp_ne_var (by simp)), argHeadBad_app (by simp),
      argHeadBad_shiftTyp L _ n c, argHeadBad_shiftTyp L u n c]
  | TAbs _ t, n, c => by simp [shiftTyp, argHeadBad, argHeadBad_shiftTyp L t]
  | TApp (Var i) _, n, c => by simp [shiftTyp, argHeadBad]
  | TApp (Abs t1 t2) _, n, c | TApp (App t1 t2) _, n, c | TApp (TAbs t1 t2) _, n, c
  | TApp (TApp t1 t2) _, n, c => by
    rw [shiftTyp_tapp, argHeadBad_tapp (shiftTyp_ne_var (by simp)), argHeadBad_tapp (by simp),
      argHeadBad_shiftTyp L _ n c]

theorem getElem?_pre_append {pre L : List Typ} {n i : Nat} (hn : pre.length = n) (hi : n ≤ i) :
    (pre ++ L)[i]? = L[i - n]? := by
  rw [List.getElem?_append_right (by omega), hn]

/-- A term in which `argHeadBad` finds a badly headed free variable is untypable. -/
theorem argHeadBad_getTyp_none (L : List Typ) (f : Nat) : ∀ (a : Term) (n : Nat) (e : Env)
    (pre : List Typ), argHeadBad L n a = true → termAnns e = pre ++ L → pre.length = n →
    getTyp f e a = none
  | Var _, _, _, _, h, _, _ => by simp [argHeadBad] at h
  | Abs C t, n, e, pre, h, he, hn => by
    simp only [argHeadBad] at h
    exact getTyp_abs_none (argHeadBad_getTyp_none L f t (n + 1) (EVar e C) (C :: pre) h
      (by simp [termAnns, he]) (by simp [hn]))
  | App (Var i) u, n, e, pre, h, he, hn => by
    simp only [argHeadBad, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hi, hL⟩ | hu
    · cases hB : L[i - n]? with
      | none => rw [hB] at hL; simp [notAppHead] at hL
      | some B =>
        rw [hB] at hL
        exact getTyp_app_var_none (by rw [he, getElem?_pre_append hn hi, hB]) hL
    · exact getTyp_app_none_right (argHeadBad_getTyp_none L f u n e pre hu he hn)
  | App (Abs t1 t2) u, n, e, pre, h, he, hn | App (App t1 t2) u, n, e, pre, h, he, hn
  | App (TAbs t1 t2) u, n, e, pre, h, he, hn | App (TApp t1 t2) u, n, e, pre, h, he, hn => by
    rw [argHeadBad_app (by simp), Bool.or_eq_true] at h
    rcases h with ht | hu
    · exact getTyp_app_none_left (argHeadBad_getTyp_none L f _ n e pre ht he hn)
    · exact getTyp_app_none_right (argHeadBad_getTyp_none L f u n e pre hu he hn)
  | TAbs C t, n, e, pre, h, he, hn => by
    simp only [argHeadBad] at h
    exact getTyp_tabs_none (argHeadBad_getTyp_none L f t n (EBound e C) pre h
      (by simp [termAnns, he]) hn)
  | TApp (Var i) U, n, e, pre, h, he, hn => by
    simp only [argHeadBad, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hi, hL⟩ := h
    cases hB : L[i - n]? with
    | none => rw [hB] at hL; simp [notTAppHead] at hL
    | some B =>
      rw [hB] at hL
      exact getTyp_tapp_var_none (by rw [he, getElem?_pre_append hn hi, hB]) hL
  | TApp (Abs t1 t2) _, n, e, pre, h, he, hn | TApp (App t1 t2) _, n, e, pre, h, he, hn
  | TApp (TAbs t1 t2) _, n, e, pre, h, he, hn | TApp (TApp t1 t2) _, n, e, pre, h, he, hn => by
    rw [argHeadBad_tapp (by simp)] at h
    exact getTyp_tapp_none_left (argHeadBad_getTyp_none L f _ n e pre h he hn)

/-- The use `Var d` of the parameter heads an application to a term (resp. a type) that the
argument cannot head: `argHeadBad` holds for it, or it is a variable of the wrong head. -/
theorem useHead_getTyp_none {ctx bs : List Typ} {arg arg' : Term} {e : Env} {f : Nat}
    {notHead : Option Typ → Bool} {mk : Term → Term}
    (hbad : (argHeadBad (bs ++ ctx) 0 arg ||
      match arg with
      | Var j => notHead (bs ++ ctx)[j]?
      | _ => false) = true)
    (hshape : ∀ L n, argHeadBad L n arg' = argHeadBad L n arg)
    (hvar : ∀ j, arg = Var j → arg' = Var j) (he : termAnns e = bs ++ ctx)
    (hleft : ∀ a, getTyp f e a = none → getTyp f e (mk a) = none)
    (hvarbad : ∀ j B, (termAnns e)[j]? = some B → notHead (some B) = true →
      getTyp f e (mk (Var j)) = none)
    (hnone : notHead none = false) :
    getTyp f e (mk arg') = none := by
  rw [Bool.or_eq_true] at hbad
  rcases hbad with hbad | hbad
  · exact hleft _ (argHeadBad_getTyp_none _ f arg' 0 e [] (by rw [hshape]; exact hbad) he rfl)
  · cases arg with
    | Var j =>
      dsimp only at hbad
      rw [hvar j rfl]
      cases hB : (bs ++ ctx)[j]? with
      | none => rw [hB, hnone] at hbad; cases hbad
      | some B => rw [hB] at hbad; exact hvarbad j B (by rw [he, hB]) hbad
    | _ => simp at hbad

/-- Substituting `arg'` (the redex's argument up to `shiftTyp`, which `argHeadBad` and variables
do not see) into a body where `bodyUseBad` holds gives an untypable term. `e` is the use-site
environment of the reduct: `bs` are the body's `Abs` annotations crossed so far, `ctx` the redex's
binder list. -/
theorem bodyUseBad_getTyp_none (ctx : List Typ) (arg : Term) (f : Nat) : ∀ (body : Term)
    (bs : List Typ) (d : Nat) (arg' : Term) (e : Env),
    bodyUseBad ctx arg bs d body = true → (∀ L n, argHeadBad L n arg' = argHeadBad L n arg) →
    (∀ j, arg = Var j → arg' = Var j) → termAnns e = bs ++ ctx →
    getTyp f e (subst body d arg') = none
  | Var n, bs, d, arg', e, h, hshape, _, he => by
    simp only [bodyUseBad, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, _⟩, hbad⟩ := h
    rw [subst_var_self]
    exact argHeadBad_getTyp_none _ f arg' 0 e [] (by rw [hshape]; exact hbad) he rfl
  | Abs C t, bs, d, arg', e, h, hshape, hvar, he => by
    simp only [bodyUseBad] at h
    simp only [subst, shift_id]
    rw [Nat.add_comm 1 d]
    exact getTyp_abs_none (bodyUseBad_getTyp_none ctx arg f t (C :: bs) (d + 1) arg' (EVar e C)
      h hshape hvar (by simp [termAnns, he]))
  | App (Var n) u, bs, d, arg', e, h, hshape, hvar, he => by
    simp only [bodyUseBad] at h
    rw [Bool.or_eq_true] at h
    rw [subst_app]
    rcases h with h1 | hu
    · rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨⟨rfl, _⟩, hbad⟩ := h1
      rw [subst_var_self]
      exact useHead_getTyp_none (mk := fun a => App a (subst u n arg')) hbad
        hshape hvar he (fun _ h => getTyp_app_none_left h)
        (fun _ _ hB hb => getTyp_app_var_none hB hb) rfl
    · exact getTyp_app_none_right (bodyUseBad_getTyp_none ctx arg f u bs d arg' e hu hshape hvar he)
  | App (Abs t1 t2) u, bs, d, arg', e, h, hshape, hvar, he
  | App (App t1 t2) u, bs, d, arg', e, h, hshape, hvar, he
  | App (TAbs t1 t2) u, bs, d, arg', e, h, hshape, hvar, he
  | App (TApp t1 t2) u, bs, d, arg', e, h, hshape, hvar, he => by
    rw [bodyUseBad_app (by simp), Bool.or_eq_true] at h
    rw [subst_app]
    rcases h with ht | hu
    · exact getTyp_app_none_left (bodyUseBad_getTyp_none ctx arg f _ bs d arg' e ht hshape hvar he)
    · exact getTyp_app_none_right (bodyUseBad_getTyp_none ctx arg f u bs d arg' e hu hshape hvar he)
  | TAbs C t, bs, d, arg', e, h, hshape, hvar, he => by
    simp only [bodyUseBad] at h
    simp only [subst]
    refine getTyp_tabs_none (bodyUseBad_getTyp_none ctx arg f t bs d (shiftTyp 0 arg') (EBound e C)
      h ?_ ?_ (by simp [termAnns, he]))
    · intro L n; rw [argHeadBad_shiftTyp, hshape]
    · intro j hj; rw [hvar j hj]; rfl
  | TApp (Var n) U, bs, d, arg', e, h, hshape, hvar, he => by
    simp only [bodyUseBad, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, _⟩, hbad⟩ := h
    rw [subst_tapp, subst_var_self]
    exact useHead_getTyp_none (mk := fun a => TApp a U) hbad hshape hvar he
      (fun _ h => getTyp_tapp_none_left h) (fun _ _ hB hb => getTyp_tapp_var_none hB hb) rfl
  | TApp (Abs t1 t2) U, bs, d, arg', e, h, hshape, hvar, he
  | TApp (App t1 t2) U, bs, d, arg', e, h, hshape, hvar, he
  | TApp (TAbs t1 t2) U, bs, d, arg', e, h, hshape, hvar, he
  | TApp (TApp t1 t2) U, bs, d, arg', e, h, hshape, hvar, he => by
    rw [bodyUseBad_tapp (by simp)] at h
    rw [subst_tapp]
    exact getTyp_tapp_none_left (bodyUseBad_getTyp_none ctx arg f _ bs d arg' e h hshape hvar he)

/-- Class B: a term with `illTypedUse` steps to a term that is untypable at every fuel. -/
theorem illTypedUse_reduct_untypable : ∀ (t : Term) (ctx : List Typ) (e : Env),
    illTypedUse ctx t = true → termAnns e = ctx →
    ∃ t', pstep t = some t' ∧ ∀ f, getTyp f e t' = none
  | Var _, _, _, h, _ => by simp [illTypedUse] at h
  | Abs C t, ctx, e, h, he => by
    simp only [illTypedUse] at h
    obtain ⟨t', hs, hn⟩ := illTypedUse_reduct_untypable t (C :: ctx) (EVar e C) h
      (by simp [termAnns, he])
    exact ⟨Abs C t', pstep_abs hs, fun f => getTyp_abs_none (hn f)⟩
  | App (Abs A body) arg, ctx, e, h, he => by
    simp only [illTypedUse, Bool.and_eq_true] at h
    obtain ⟨⟨hb, ha⟩, hu⟩ := h
    refine ⟨subst body 0 arg, ?_, fun f => ?_⟩
    · simp [pstep, fromMaybe, pstep_none_of_noRedex body hb, pstep_none_of_noRedex arg ha]
    · exact bodyUseBad_getTyp_none ctx arg f body [] 0 arg e hu (fun _ _ => rfl)
        (fun _ hj => hj) (by simp [he])
  | App (Var n) u, ctx, e, h, he | App (App t1 t2) u, ctx, e, h, he
  | App (TAbs t1 t2) u, ctx, e, h, he | App (TApp t1 t2) u, ctx, e, h, he => by
    rw [illTypedUse_app (by simp), Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨ht, _⟩ | ⟨_, hu⟩
    · obtain ⟨t', hs, hn⟩ := illTypedUse_reduct_untypable _ ctx e ht he
      exact ⟨_, pstep_app_left (by simp) hs, fun f => getTyp_app_none_left (hn f)⟩
    · obtain ⟨u', hs, hn⟩ := illTypedUse_reduct_untypable u ctx e hu he
      exact ⟨_, pstep_app_right (by simp) hs, fun f => getTyp_app_none_right (hn f)⟩
  | TAbs C t, ctx, e, h, he => by
    simp only [illTypedUse] at h
    obtain ⟨t', hs, hn⟩ := illTypedUse_reduct_untypable t ctx (EBound e C) h (by simp [termAnns, he])
    exact ⟨TAbs C t', pstep_tabs hs, fun f => getTyp_tabs_none (hn f)⟩
  | TApp (TAbs _ _) _, _, _, h, _ => by simp [illTypedUse] at h
  | TApp (Var n) U, ctx, e, h, he | TApp (Abs t1 t2) U, ctx, e, h, he
  | TApp (App t1 t2) U, ctx, e, h, he | TApp (TApp t1 t2) U, ctx, e, h, he => by
    rw [illTypedUse_tapp (by simp)] at h
    obtain ⟨t', hs, hn⟩ := illTypedUse_reduct_untypable _ ctx e h he
    exact ⟨_, pstep_tapp (by simp) hs, fun f => getTyp_tapp_none_left (hn f)⟩

/-! ## Class A: the reduct's type clashes with the input's -/

/-- `Y` and `X` are the same `Arr` / `All` wrapper around two types whose heads clash. -/
inductive Clash : Typ → Typ → Prop
  | head {B A : Typ} : headClash B A = true → Clash B A
  | arr {C B A : Typ} : Clash B A → Clash (Arr C B) (Arr C A)
  | all {C B A : Typ} : Clash B A → Clash (All C B) (All C A)

theorem subCheck_false_of_headClash {B A : Typ} (h : headClash B A = true) (f : Nat) (e : Env) :
    subCheck f e B A = false := by
  cases f with
  | zero => rfl
  | succ f => cases B <;> cases A <;> simp_all [headClash, subCheck]

theorem Clash.subCheck_false {Y X : Typ} (h : Clash Y X) : ∀ f e, subCheck f e Y X = false := by
  induction h with
  | head h => exact subCheck_false_of_headClash h
  | arr _ ih => intro f e; cases f with
    | zero => rfl
    | succ f => simp [subCheck, ih]
  | all _ ih => intro f e; cases f with
    | zero => rfl
    | succ f => simp [subCheck, ih]

theorem pstep_none_of_useChain : ∀ (body : Term) (k : Nat) (bs : List Typ),
    useChain k body = some bs → pstep body = none
  | Var _, _, _, _ => rfl
  | Abs C t, k, bs, h => by
    simp only [useChain, Option.map_eq_some_iff] at h
    obtain ⟨bs', h', _⟩ := h
    simp [pstep, pstep_none_of_useChain t (k + 1) bs' h']
  | TAbs C t, k, bs, h => by
    simp only [useChain] at h
    simp [pstep, pstep_none_of_useChain t k bs h]
  | App _ _, _, _, h => by simp [useChain] at h
  | TApp _ _, _, _, h => by simp [useChain] at h

/-- Along a body chain that returns the parameter (`useChain`), the input's body type and the
reduct's type are the same wrapper around the parameter's type (in `eIn`) and the captured
variable's type (in `eOut`). -/
theorem useChain_clash (j : Nat) (f f' : Nat) : ∀ (body : Term) (k : Nat) (bs : List Typ)
    (eIn eOut : Env) (A B X Y : Typ),
    useChain k body = some bs → (termAnns eIn)[k]? = some A → (bs ++ termAnns eOut)[j]? = some B →
    headClash B A = true → getTyp f eIn body = some X →
    getTyp f' eOut (subst body k (Var j)) = some Y → Clash Y X
  | Var n, k, bs, eIn, eOut, A, B, X, Y, hu, hA, hB, hc, hX, hY => by
    simp only [useChain] at hu
    split at hu
    · rename_i hnk
      subst hnk
      simp only [Option.some.injEq] at hu
      subst hu
      rw [subst_var_self] at hY
      refine Clash.head ?_
      rw [headClash_headOf, getVar_headOf eOut j Y B (getTyp_var_some hY) hB,
        getVar_headOf eIn n X A (getTyp_var_some hX) hA, ← headClash_headOf]
      exact hc
    · cases hu
  | Abs C t, k, bs, eIn, eOut, A, B, X, Y, hu, hA, hB, hc, hX, hY => by
    simp only [useChain, Option.map_eq_some_iff] at hu
    obtain ⟨bs', hu', rfl⟩ := hu
    obtain ⟨X', hX', rfl⟩ := getTyp_abs_some hX
    simp only [subst, shift_id] at hY
    obtain ⟨Y', hY', rfl⟩ := getTyp_abs_some hY
    rw [Nat.add_comm 1 k] at hY'
    exact Clash.arr (useChain_clash j f f' t (k + 1) bs' (EVar eIn C) (EVar eOut C) A B X' Y' hu'
      (by simpa [termAnns] using hA) (by simpa [termAnns] using hB) hc hX' hY')
  | TAbs C t, k, bs, eIn, eOut, A, B, X, Y, hu, hA, hB, hc, hX, hY => by
    simp only [useChain] at hu
    obtain ⟨X', hX', rfl⟩ := getTyp_tabs_some hX
    simp only [subst, shiftTyp] at hY
    obtain ⟨Y', hY', rfl⟩ := getTyp_tabs_some hY
    exact Clash.all (useChain_clash j f f' t k bs (EBound eIn C) (EBound eOut C) A B X' Y' hu
      (by simpa [termAnns] using hA) (by simpa [termAnns] using hB) hc hX' (by simpa using hY'))
  | App _ _, _, _, _, _, _, _, _, _, hu, _, _, _, _, _ => by simp [useChain] at hu
  | TApp _ _, _, _, _, _, _, _, _, _, hu, _, _, _, _, _ => by simp [useChain] at hu

theorem getTyp_app_some {f : Nat} {e : Env} {t1 t2 : Term} {X : Typ}
    (h : getTyp f e (App t1 t2) = some X) :
    ∃ T1 a, getTyp f e t1 = some T1 ∧ promoteTVar f e T1 = some (Arr a X) := by
  simp only [getTyp] at h
  split at h
  · cases h
  · rename_i T1 hT1
    split at h
    · rename_i a b hp
      split at h
      · split at h
        · simp only [Option.some.injEq] at h
          subst h
          exact ⟨T1, a, hT1, hp⟩
        · cases h
      · cases h
    · cases h

/-- The type of a redex `App (Abs A body) arg` is the type of `body`. -/
theorem getTyp_redex_some {f : Nat} {e : Env} {A : Typ} {body arg : Term} {X : Typ}
    (h : getTyp f e (App (Abs A body) arg) = some X) : getTyp f (EVar e A) body = some X := by
  obtain ⟨T1, a, h1, hp⟩ := getTyp_app_some h
  obtain ⟨Tb, hb, rfl⟩ := getTyp_abs_some h1
  rcases promoteTVar_nonvar f e (Arr A Tb) (by simp) with hp' | hp' <;> rw [hp'] at hp
  · cases hp
  · simp only [Option.some.injEq, Arr.injEq] at hp
    rw [← hp.2]
    exact hb

theorem capturedClash_reduct_clash (ctx : List Typ) (e : Env) (t : Term)
    (h : capturedClash ctx t = true) (he : termAnns e = ctx) :
    ∃ t', pstep t = some t' ∧
      ∀ f f' X Y, getTyp f e t = some X → getTyp f' e t' = some Y → Clash Y X := by
  match t, h with
  | App (Abs A body) (Var j), h =>
    simp only [capturedClash] at h
    split at h
    · rename_i bs hbs
      split at h
      · rename_i B hB
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        refine ⟨subst body 0 (Var j), ?_, fun f f' X Y hX hY => ?_⟩
        · simp [pstep, fromMaybe, pstep_none_of_useChain body 0 bs hbs]
        · exact useChain_clash j f f' body 0 bs (EVar e A) e A B X Y hbs (by simp [termAnns])
            (by rw [he]; exact hB) h.2 (getTyp_redex_some hX) hY
      · cases h
    · cases h

/-- Class A: a term with `wrongTypeUse` steps to a term whose type (if any) clashes with the
input's. -/
theorem wrongTypeUse_reduct_clash : ∀ (t : Term) (ctx : List Typ) (e : Env),
    wrongTypeUse ctx t = true → termAnns e = ctx →
    ∃ t', pstep t = some t' ∧
      ∀ f f' X Y, getTyp f e t = some X → getTyp f' e t' = some Y → Clash Y X
  | Abs C t, ctx, e, h, he => by
    simp only [wrongTypeUse] at h
    obtain ⟨t', hs, hc⟩ := wrongTypeUse_reduct_clash t (C :: ctx) (EVar e C) h
      (by simp [termAnns, he])
    refine ⟨Abs C t', pstep_abs hs, fun f f' X Y hX hY => ?_⟩
    obtain ⟨X', hX', rfl⟩ := getTyp_abs_some hX
    obtain ⟨Y', hY', rfl⟩ := getTyp_abs_some hY
    exact Clash.arr (hc f f' X' Y' hX' hY')
  | TAbs C t, ctx, e, h, he => by
    simp only [wrongTypeUse] at h
    obtain ⟨t', hs, hc⟩ := wrongTypeUse_reduct_clash t ctx (EBound e C) h (by simp [termAnns, he])
    refine ⟨TAbs C t', pstep_tabs hs, fun f f' X Y hX hY => ?_⟩
    obtain ⟨X', hX', rfl⟩ := getTyp_tabs_some hX
    obtain ⟨Y', hY', rfl⟩ := getTyp_tabs_some hY
    exact Clash.all (hc f f' X' Y' hX' hY')
  | Var n, ctx, e, h, he => capturedClash_reduct_clash ctx e _ (by simpa [wrongTypeUse] using h) he
  | App t u, ctx, e, h, he =>
    capturedClash_reduct_clash ctx e _ (by simpa [wrongTypeUse] using h) he
  | TApp t U, ctx, e, h, he =>
    capturedClash_reduct_clash ctx e _ (by simpa [wrongTypeUse] using h) he

/-! ## Bug soundness -/

/-- `typeCheck` with fuel `n` in place of `1000`, on the buggy checker. -/
def typeCheckAt (n : Nat) (e : Env) (t : Term) (ty : Typ) : Bool :=
  match getTyp n e t with
  | some ty' => subCheck n e ty' ty
  | none => false

theorem typeCheck_eq_typeCheckAt (e : Env) (t : Term) (ty : Typ) :
    typeCheck e t ty = typeCheckAt 1000 e t ty := rfl

/-- For a valid member of b, the buggy step's reduct is rejected by the buggy checker at the
input's type at *every* fuel. -/
theorem member_reduct_rejected (x : Input) (hv : Valid x) (hm : member x = true) :
    ∃ X t', getTyp 40 .Empty x.t = some X ∧ pstep x.t = some t' ∧
      ∀ n, typeCheckAt n .Empty t' X = false := by
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp hv
  simp only [member, Bool.or_eq_true] at hm
  rcases hm with hA | hB
  · obtain ⟨t', hs, hc⟩ := wrongTypeUse_reduct_clash x.t [] .Empty hA rfl
    refine ⟨X, t', hX, hs, fun n => ?_⟩
    unfold typeCheckAt
    split
    · rename_i Y hY
      exact (hc 40 n X Y hX hY).subCheck_false n .Empty
    · rfl
  · obtain ⟨t', hs, hn⟩ := illTypedUse_reduct_untypable x.t [] .Empty hB rfl
    exact ⟨X, t', hX, hs, fun n => by simp [typeCheckAt, hn n]⟩

/-- **BS**: every valid member of b fails P. -/
theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro x hv hm hP
  obtain ⟨X, t', hX, hs, hrej⟩ := member_reduct_rejected x hv hm
  apply hP
  simp only [SpecSb_shift_var_no_incr.prop_SinglePreserve, hX, hs,
    SpecLibSb_shift_var_no_incr.mtypeCheck, typeCheck_eq_typeCheckAt, hrej]

end SystemF.Claims.shift_var_no_incr
