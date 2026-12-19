import EtnaLean.SystemF.Claims.tshift_tvar_all.Basic
/-!
# SystemF/tshift_tvar_all: bug soundness, family B

Family B: a β-redex `App (Abs _ f) arg` whose body `f` uses the bound variable under `k ≥ 1`
type abstractions, and whose argument contains `TAbs c (Abs (TVar 0) (App (Var 0) u))` (or
`TApp (Var 0) T`). `subst` passes each of the `k` `TAbs` with the buggy `shiftTyp 0`, which adds one
to every annotation, so the copy of the argument at the use site has `Abs (TVar k) ...`: `y`'s type
now names the `(k-1)`-th enclosing bound, which b says is `Top` or a `∀` (resp. `Top` or an arrow).
`promoteTVar` follows that bound (`promoteTVar_usedBound`), finds no arrow (no `∀`), and the
application gets no type; `getTyp` is strict (`Reach.getTyp_none`), so the whole reduct has none.

The proof follows the path b describes, in three steps:
- `ruse_red` (`argHasBoundUse` ⇒ `RUse 0` on the stepped argument), `RUse.shiftTyp`
  (`shiftTyp` raises the annotation `TVar m` to `TVar (m+1)`), `RUse.shift` (`shift` keeps it);
- `bodyThenArg_bad`: the substituted copy at the use site satisfies `RUse k k`, so it is `BadAt`;
- `famB_bad`: the context around the redex keeps the path.
Fuel plays no role: the reduct is untyped at every fuel.
-/

namespace SystemF.Claims.tshift_tvar_all
open SystemF Typ Term Env

/-! ## Reachable subterms and strictness of `getTyp` -/

/-- `s` (in environment `e'`) is reached from `t` (in `e`) through binders and both sides of
applications and type applications. -/
inductive Reach : Env → Term → Env → Term → Prop
  | refl (e : Env) (t : Term) : Reach e t e t
  | abs {e ty t e' s} : Reach (EVar e ty) t e' s → Reach e (Abs ty t) e' s
  | tabs {e ty t e' s} : Reach (EBound e ty) t e' s → Reach e (TAbs ty t) e' s
  | appL {e t1 t2 e' s} : Reach e t1 e' s → Reach e (App t1 t2) e' s
  | appR {e t1 t2 e' s} : Reach e t2 e' s → Reach e (App t1 t2) e' s
  | tapp {e t ty e' s} : Reach e t e' s → Reach e (TApp t ty) e' s

/-- `getTyp` is strict: a typed term has typed reachable subterms. -/
theorem Reach.getTyp_isSome {n : Nat} {e t e' s} (h : Reach e t e' s)
    (ht : (Sb.getTyp n e t).isSome = true) : (Sb.getTyp n e' s).isSome = true := by
  induction h with
  | refl => exact ht
  | abs _ ih =>
    apply ih; simp only [Sb_tshift_tvar_all.getTyp] at ht; split at ht <;> simp_all
  | tabs _ ih =>
    apply ih; simp only [Sb_tshift_tvar_all.getTyp] at ht; split at ht <;> simp_all
  | appL _ ih =>
    apply ih; simp only [Sb_tshift_tvar_all.getTyp] at ht; split at ht <;> simp_all
  | appR _ ih =>
    apply ih; simp only [Sb_tshift_tvar_all.getTyp] at ht
    split at ht
    · simp at ht
    · split at ht
      · split at ht <;> simp_all
      · simp at ht
  | tapp _ ih =>
    apply ih; simp only [Sb_tshift_tvar_all.getTyp] at ht; split at ht <;> simp_all

theorem Reach.trans {e t e1 s1 e2 s2} (h1 : Reach e t e1 s1) (h2 : Reach e1 s1 e2 s2) :
    Reach e t e2 s2 := by
  induction h1 with
  | refl => exact h2
  | abs _ ih => exact .abs (ih h2)
  | tabs _ ih => exact .tabs (ih h2)
  | appL _ ih => exact .appL (ih h2)
  | appR _ ih => exact .appR (ih h2)
  | tapp _ ih => exact .tapp (ih h2)

/-- `t` reaches a subterm that has no type at any fuel. -/
def BadAt (e : Env) (t : Term) : Prop :=
  ∃ e' s, Reach e t e' s ∧ ∀ n, Sb.getTyp n e' s = none

theorem BadAt.getTyp_none {e t} (h : BadAt e t) (n : Nat) : Sb.getTyp n e t = none := by
  obtain ⟨e', s, hr, hs⟩ := h
  cases ht : Sb.getTyp n e t with
  | none => rfl
  | some _ =>
    have := hr.getTyp_isSome (n := n) (by simp [ht])
    simp [hs n] at this

theorem BadAt.of_reach {e t e' s} (hr : Reach e t e' s) (h : BadAt e' s) : BadAt e t := by
  obtain ⟨e'', s', hr', hs⟩ := h
  exact ⟨e'', s', hr.trans hr', hs⟩

/-! ## Following a type variable's bounds -/

theorem promoteTVar_chase (L P : List Typ) (e : Env) (he : bounds e = P ++ L) :
    ∀ (fuel i n : Nat) (b T : Typ), chaseBound fuel L i = some b →
      Sb.promoteTVar n e (TVar (P.length + i)) = some T → typHead T = typHead b := by
  intro fuel
  induction fuel with
  | zero => intro i n b T h; simp [chaseBound] at h
  | succ fuel ih =>
    intro i n b T hc hp
    cases n with
    | zero => simp [Sb_tshift_tvar_all.promoteTVar] at hp
    | succ n =>
      simp only [Sb_tshift_tvar_all.promoteTVar, getBound_eq, he, nthTyp_append] at hp
      simp only [chaseBound] at hc
      cases hL : nthTyp L i with
      | none => simp [hL] at hc
      | some b0 =>
        simp only [hL, Option.map_some] at hp hc
        cases b0 with
        | TVar j =>
          simp only [bump] at hp
          have : j + (P.length + i + 1) = P.length + (i + 1 + j) := by omega
          rw [this] at hp
          exact ih _ _ _ _ hc hp
        | Top =>
          simp at hc; subst hc
          exact (promoteTVar_of_head (by simp [typHead, bump]) hp) ▸ rfl
        | Arr _ _ =>
          simp at hc; subst hc
          rw [promoteTVar_of_head (by simp [typHead, bump]) hp, typHead_bump]
        | All _ _ =>
          simp at hc; subst hc
          rw [promoteTVar_of_head (by simp [typHead, bump]) hp, typHead_bump]

/-- In an environment with bounds `c :: ap ++ fo`, the type variable `i + 1` promotes (if at all)
to a type with the head of `usedBound ap fo i`. -/
theorem promoteTVar_usedBound {ap fo : List Typ} {i : Nat} {b : Typ}
    (hb : usedBound ap fo i = some b) {e : Env} {c : Typ} (he : bounds e = c :: (ap ++ fo))
    {n : Nat} {T : Typ} (hp : Sb.promoteTVar n e (TVar (i + 1)) = some T) :
    typHead T = typHead b := by
  unfold usedBound at hb
  split at hb
  · rename_i hlt
    cases n with
    | zero => simp [Sb_tshift_tvar_all.promoteTVar] at hp
    | succ n =>
      simp only [Sb_tshift_tvar_all.promoteTVar, getBound_eq, he, nthTyp,
        nthTyp_append_lt _ _ _ hlt] at hp
      cases hn : nthTyp ap i with
      | none => simp [hn] at hb
      | some b0 =>
        simp only [hn, Option.map_some] at hp hb
        cases b0 with
        | TVar _ => simp at hb
        | Top => simp at hb; subst hb; exact (promoteTVar_of_head (by simp [typHead, bump]) hp) ▸ rfl
        | Arr _ _ =>
          simp at hb; subst hb
          rw [promoteTVar_of_head (by simp [typHead, bump]) hp, typHead_bump]
        | All _ _ =>
          simp at hb; subst hb
          rw [promoteTVar_of_head (by simp [typHead, bump]) hp, typHead_bump]
  · rename_i hge
    have hidx : i + 1 = (c :: ap).length + (i - ap.length) := by simp; omega
    rw [hidx] at hp
    exact promoteTVar_chase fo (c :: ap) e (by simp [he]) _ _ _ _ _ hb hp

/-! ## The argument's bound use, through stepping and shifting -/

/-- A copy of a family-B argument: along binders and applications,
`TAbs c (Abs (TVar m) (App (Var 0) u))` (resp. `TApp (Var 0) T`) where the bound
`usedBound ap fo (k - 1)` is `Top` or a `∀` (resp. `Top` or an arrow). `m` is the annotation, which
each `shiftTyp` raises; `ap` the bounds of the copy's own `TAbs` on the path. -/
inductive RUse (m k : Nat) (fo : List Typ) : List Typ → Term → Prop
  | app {ap : List Typ} {c : Typ} {u : Term} {b : Typ} :
      usedBound ap fo (k - 1) = some b → notArrNorTVar b = true →
      RUse m k fo ap (TAbs c (Abs (TVar m) (App (Var 0) u)))
  | tapp {ap : List Typ} {c T b : Typ} :
      usedBound ap fo (k - 1) = some b → notAllNorTVar b = true →
      RUse m k fo ap (TAbs c (Abs (TVar m) (TApp (Var 0) T)))
  | tabs {ap : List Typ} {c : Typ} {t : Term} : RUse m k fo (c :: ap) t → RUse m k fo ap (TAbs c t)
  | abs {ap : List Typ} {ty : Typ} {t : Term} : RUse m k fo ap t → RUse m k fo ap (Abs ty t)
  | appL {ap : List Typ} {t1 t2 : Term} : RUse m k fo ap t1 → RUse m k fo ap (App t1 t2)
  | appR {ap : List Typ} {t1 t2 : Term} : RUse m k fo ap t2 → RUse m k fo ap (App t1 t2)
  | tappF {ap : List Typ} {t : Term} {T : Typ} : RUse m k fo ap t → RUse m k fo ap (TApp t T)

/-- Stepping keeps b's path in the argument (`red`: off-path redexes may reduce). -/
theorem ruse_red {k : Nat} {fo : List Typ} :
    ∀ (t : Term) (ap : List Typ), argHasBoundUse k fo ap t = true → RUse 0 k fo ap (red t) := by
  intro t
  induction t with
  | Var _ => intro ap h; simp [argHasBoundUse] at h
  | Abs ty t ih => intro ap h; simp only [argHasBoundUse] at h; simpa using RUse.abs (ih ap h)
  | App t1 t2 ih1 ih2 =>
    intro ap h
    have hne : ∀ a b, t1 ≠ Abs a b := by
      intro a b hab; subst hab; simp [argHasBoundUse] at h
    rw [red_app _ hne]
    have h' : argHasBoundUse k fo ap t1 = true ∨ argHasBoundUse k fo ap t2 = true := by
      cases t1 <;> simp_all [argHasBoundUse]
    rcases h' with h' | h'
    · exact .appL (ih1 ap h')
    · exact .appR (ih2 ap h')
  | TApp t T ih =>
    intro ap h
    have hne : ∀ a b, t ≠ TAbs a b := by
      intro a b hab; subst hab; simp [argHasBoundUse] at h
    rw [red_tapp _ hne]
    have h' : argHasBoundUse k fo ap t = true := by cases t <;> simp_all [argHasBoundUse]
    exact .tappF (ih ap h')
  | TAbs c t ih =>
    intro ap h
    simp only [argHasBoundUse, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rename_i u
        split at h
        · rename_i b hb
          have hne : ∀ a b, (Var 0) ≠ Abs a b := by intro a b hab; cases hab
          simp only [red_tabs, red_abs, red_app _ hne, red_var]
          exact .app hb h
        · simp at h
      · rename_i T
        split at h
        · rename_i b hb
          have hne : ∀ a b, (Var 0) ≠ TAbs a b := by intro a b hab; cases hab
          simp only [red_tabs, red_abs, red_tapp _ hne, red_var]
          exact .tapp hb h
        · simp at h
      · simp at h
    · simpa using RUse.tabs (ih (c :: ap) h)

theorem notArrNorTVar_congr {b b' : Typ} (h : typHead b' = typHead b) :
    notArrNorTVar b' = notArrNorTVar b := by
  cases b <;> cases b' <;> simp_all [typHead, notArrNorTVar]

theorem notAllNorTVar_congr {b b' : Typ} (h : typHead b' = typHead b) :
    notAllNorTVar b' = notAllNorTVar b := by
  cases b <;> cases b' <;> simp_all [typHead, notAllNorTVar]

theorem nthTyp_map (g : Typ → Typ) : ∀ (ap : List Typ) (i : Nat),
    nthTyp (ap.map g) i = (nthTyp ap i).map g
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ap, i + 1 => nthTyp_map g ap i

/-- Bumping the path's own bounds keeps the head of the used bound. -/
theorem usedBound_bump {ap fo : List Typ} {i : Nat} {b : Typ} (h : usedBound ap fo i = some b) :
    ∃ b', usedBound (ap.map (bump 1)) fo i = some b' ∧ typHead b' = typHead b := by
  unfold usedBound at h ⊢
  simp only [List.length_map]
  split
  · rename_i hlt
    simp only [hlt, ite_true] at h
    rw [nthTyp_map]
    cases hn : nthTyp ap i with
    | none => simp [hn] at h
    | some b0 =>
      simp only [hn] at h
      cases b0 with
      | TVar _ => simp at h
      | Top => simp at h; subst h; exact ⟨Top, by simp [bump], rfl⟩
      | Arr a1 a2 => simp at h; subst h; exact ⟨bump 1 (Arr a1 a2), by simp [bump], rfl⟩
      | All a1 a2 => simp at h; subst h; exact ⟨bump 1 (All a1 a2), by simp [bump], rfl⟩
  · rename_i hge
    simp only [hge, ite_false] at h
    exact ⟨b, h, rfl⟩

theorem RUse.shiftTyp {m k : Nat} {fo ap : List Typ} {t : Term} (h : RUse m k fo ap t) :
    ∀ x, RUse (m + 1) k fo (ap.map (bump 1)) (Sb.shiftTyp x t) := by
  induction h with
  | app hb hn =>
    intro x
    obtain ⟨b', hb', hh⟩ := usedBound_bump hb
    simp only [Sb_tshift_tvar_all.shiftTyp, tshift_eq_bump, bump]
    exact .app hb' (by rw [notArrNorTVar_congr hh]; exact hn)
  | tapp hb hn =>
    intro x
    obtain ⟨b', hb', hh⟩ := usedBound_bump hb
    simp only [Sb_tshift_tvar_all.shiftTyp, tshift_eq_bump, bump]
    exact .tapp hb' (by rw [notAllNorTVar_congr hh]; exact hn)
  | tabs _ ih =>
    intro x
    simp only [Sb_tshift_tvar_all.shiftTyp, tshift_eq_bump]
    exact .tabs (ih _)
  | abs _ ih => intro x; exact .abs (ih x)
  | appL _ ih => intro x; exact .appL (ih x)
  | appR _ ih => intro x; exact .appR (ih x)
  | tappF _ ih => intro x; exact .tappF (ih x)

theorem RUse.shift {m k : Nat} {fo ap : List Typ} {t : Term} (h : RUse m k fo ap t) :
    ∀ x : Int, RUse m k fo ap (Sb.shift x t) := by
  induction h with
  | app hb hn =>
    intro x
    simp only [Sb_tshift_tvar_all.shift]
    have : ¬ ((((1 + x.toNat : Nat) : Int)).toNat ≤ 0) := by omega
    simp only [this, ite_false]
    exact .app hb hn
  | tapp hb hn =>
    intro x
    simp only [Sb_tshift_tvar_all.shift]
    have : ¬ ((((1 + x.toNat : Nat) : Int)).toNat ≤ 0) := by omega
    simp only [this, ite_false]
    exact .tapp hb hn
  | tabs _ ih => intro x; exact .tabs (ih x)
  | abs _ ih => intro x; exact .abs (ih _)
  | appL _ ih => intro x; exact .appL (ih x)
  | appR _ ih => intro x; exact .appR (ih x)
  | tappF _ ih => intro x; exact .tappF (ih x)

/-- At the use site (`m = k ≥ 1`, bounds `ap ++ fo`), the copy reaches an untypable application. -/
theorem RUse.bad {k : Nat} (hk : 1 ≤ k) {fo ap : List Typ} {t : Term} (h : RUse k k fo ap t) :
    ∀ e, bounds e = ap ++ fo → BadAt e t := by
  induction h with
  | @app ap c u b hb hn =>
    intro e he
    refine ⟨EVar (EBound e c) (TVar k), App (Var 0) u, .tabs (.abs (.refl _ _)), fun n => ?_⟩
    simp only [Sb_tshift_tvar_all.getTyp, getVar_evar_zero]
    cases hw : Sb.wfEnv (EVar (EBound e c) (TVar k)) with
    | false => simp
    | true =>
      simp only [ite_true]
      cases hp : Sb.promoteTVar n (EVar (EBound e c) (TVar k)) (TVar k) with
      | none => simp
      | some R =>
        have hp' : Sb.promoteTVar n (EVar (EBound e c) (TVar k)) (TVar ((k - 1) + 1)) = some R := by
          rw [Nat.sub_add_cancel hk]; exact hp
        have := promoteTVar_usedBound hb (c := c) (by simp [bounds, he]) hp'
        cases R <;> cases b <;> simp_all [typHead, notArrNorTVar]
  | @tapp ap c T b hb hn =>
    intro e he
    refine ⟨EVar (EBound e c) (TVar k), TApp (Var 0) T, .tabs (.abs (.refl _ _)), fun n => ?_⟩
    simp only [Sb_tshift_tvar_all.getTyp, getVar_evar_zero]
    cases hw : Sb.wfEnv (EVar (EBound e c) (TVar k)) with
    | false => simp
    | true =>
      simp only [ite_true]
      cases hp : Sb.promoteTVar n (EVar (EBound e c) (TVar k)) (TVar k) with
      | none => simp
      | some R =>
        have hp' : Sb.promoteTVar n (EVar (EBound e c) (TVar k)) (TVar ((k - 1) + 1)) = some R := by
          rw [Nat.sub_add_cancel hk]; exact hp
        have := promoteTVar_usedBound hb (c := c) (by simp [bounds, he]) hp'
        cases R <;> cases b <;> simp_all [typHead, notAllNorTVar]
  | tabs _ ih =>
    intro e he
    exact BadAt.of_reach (.tabs (.refl _ _)) (ih _ (by simp [bounds, he]))
  | abs _ ih => intro e he; exact BadAt.of_reach (.abs (.refl _ _)) (ih _ (by simp [bounds, he]))
  | appL _ ih => intro e he; exact BadAt.of_reach (.appL (.refl _ _)) (ih e he)
  | appR _ ih => intro e he; exact BadAt.of_reach (.appR (.refl _ _)) (ih e he)
  | tappF _ ih => intro e he; exact BadAt.of_reach (.tapp (.refl _ _)) (ih e he)

/-! ## The function body and the context -/

/-- Along b's path in the body `f` (cutoff `n`, `k` type abstractions passed, bounds `bs`), any
argument copy satisfying `RUse k K fo` substitutes into an untypable reduct. -/
theorem bodyThenArg_bad (arg : Term) : ∀ (f : Term) (n k : Nat) (bs : List Typ),
    bodyThenArg arg n k bs f = true →
    ∃ K fo, 1 ≤ K ∧ argHasBoundUse K fo [] arg = true ∧
      ∀ (a : Term) (e : Env), RUse k K fo [] a → bounds e = bs → BadAt e (Sb.subst (red f) n a) := by
  intro f
  induction f with
  | Var j =>
    intro n k bs h
    simp only [bodyThenArg, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hk⟩, hu⟩ := h
    refine ⟨k, bs, hk, hu, fun a e ha he => ?_⟩
    simp only [red_var, Sb_tshift_tvar_all.subst, Nat.lt_irrefl, ite_false, ite_true]
    exact ha.bad hk e (by simpa using he)
  | Abs ty f ih =>
    intro n k bs h
    simp only [bodyThenArg] at h
    obtain ⟨K, fo, hK, hu, H⟩ := ih (n + 1) k bs h
    refine ⟨K, fo, hK, hu, fun a e ha he => ?_⟩
    simp only [red_abs, Sb_tshift_tvar_all.subst, Nat.add_comm 1 n]
    exact BadAt.of_reach (.abs (.refl _ _)) (H _ _ (ha.shift 0) (by simpa [bounds] using he))
  | TAbs b f ih =>
    intro n k bs h
    simp only [bodyThenArg] at h
    obtain ⟨K, fo, hK, hu, H⟩ := ih n (k + 1) (b :: bs) h
    refine ⟨K, fo, hK, hu, fun a e ha he => ?_⟩
    simp only [red_tabs, Sb_tshift_tvar_all.subst]
    exact BadAt.of_reach (.tabs (.refl _ _)) (H _ _ (by simpa using ha.shiftTyp 0)
      (by simp [bounds, he]))
  | App f1 f2 ih1 ih2 =>
    intro n k bs h
    have hne : ∀ a b, f1 ≠ Abs a b := by
      intro a b hab; subst hab; simp [bodyThenArg] at h
    have h' : bodyThenArg arg n k bs f1 = true ∨ bodyThenArg arg n k bs f2 = true := by
      cases f1 <;> simp_all [bodyThenArg]
    rcases h' with h' | h'
    · obtain ⟨K, fo, hK, hu, H⟩ := ih1 n k bs h'
      refine ⟨K, fo, hK, hu, fun a e ha he => ?_⟩
      simp only [red_app _ hne, Sb_tshift_tvar_all.subst]
      exact BadAt.of_reach (.appL (.refl _ _)) (H a e ha he)
    · obtain ⟨K, fo, hK, hu, H⟩ := ih2 n k bs h'
      refine ⟨K, fo, hK, hu, fun a e ha he => ?_⟩
      simp only [red_app _ hne, Sb_tshift_tvar_all.subst]
      exact BadAt.of_reach (.appR (.refl _ _)) (H a e ha he)
  | TApp f T ih =>
    intro n k bs h
    have hne : ∀ a b, f ≠ TAbs a b := by
      intro a b hab; subst hab; simp [bodyThenArg] at h
    have h' : bodyThenArg arg n k bs f = true := by cases f <;> simp_all [bodyThenArg]
    obtain ⟨K, fo, hK, hu, H⟩ := ih n k bs h'
    refine ⟨K, fo, hK, hu, fun a e ha he => ?_⟩
    simp only [red_tapp _ hne, Sb_tshift_tvar_all.subst]
    exact BadAt.of_reach (.tapp (.refl _ _)) (H a e ha he)

/-- **Family B**: a member steps, and its reduct reaches an untypable subterm. -/
theorem famB_bad : ∀ (t : Term) (bs : List Typ), famB bs t = true →
    ∀ e, bounds e = bs → ∃ t', Sb.pstep t = some t' ∧ BadAt e t' := by
  intro t
  induction t with
  | Var _ => intro bs h; simp [famB] at h
  | Abs ty t ih =>
    intro bs h e he
    simp only [famB] at h
    obtain ⟨t', ht', hb⟩ := ih bs h (EVar e ty) (by simpa [bounds] using he)
    exact ⟨_, by rw [pstep_abs, ht']; rfl, BadAt.of_reach (.abs (.refl _ _)) hb⟩
  | TAbs d t ih =>
    intro bs h e he
    simp only [famB] at h
    obtain ⟨t', ht', hb⟩ := ih (d :: bs) h (EBound e d) (by simp [bounds, he])
    exact ⟨_, by rw [pstep_tabs, ht']; rfl, BadAt.of_reach (.tabs (.refl _ _)) hb⟩
  | App t1 t2 ih1 ih2 =>
    intro bs h e he
    by_cases habs : ∃ a b, t1 = Abs a b
    · obtain ⟨T, f, rfl⟩ := habs
      simp only [famB] at h
      obtain ⟨K, fo, _, hu, H⟩ := bodyThenArg_bad t2 f 0 0 bs h
      exact ⟨_, pstep_beta T f t2, H _ e (ruse_red t2 [] hu) he⟩
    · have hne : ∀ a b, t1 ≠ Abs a b := fun a b hab => habs ⟨a, b, hab⟩
      have h' : famB bs t1 = true ∨ famB bs t2 = true := by
        cases t1 <;> simp_all [famB]
      rcases h' with h' | h'
      · obtain ⟨t1', ht1, hb⟩ := ih1 bs h' e he
        exact ⟨_, pstep_app_left t2 hne ht1, BadAt.of_reach (.appL (.refl _ _)) hb⟩
      · obtain ⟨t2', ht2, hb⟩ := ih2 bs h' e he
        exact ⟨_, pstep_app_right t1 hne ht2, BadAt.of_reach (.appR (.refl _ _)) hb⟩
  | TApp t T ih =>
    intro bs h e he
    have hne : ∀ a b, t ≠ TAbs a b := by
      intro a b hab; subst hab; simp [famB] at h
    have h' : famB bs t = true := by cases t <;> simp_all [famB]
    obtain ⟨t', ht', hb⟩ := ih bs h' e he
    exact ⟨_, by rw [pstep_tapp T hne, ht']; rfl, BadAt.of_reach (.tapp (.refl _ _)) hb⟩

end SystemF.Claims.tshift_tvar_all
