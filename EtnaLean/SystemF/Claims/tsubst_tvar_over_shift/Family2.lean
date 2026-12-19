import EtnaLean.SystemF.Claims.tsubst_tvar_over_shift.Witnessed
/-!
# SystemF/tsubst_tvar_over_shift: family 2, the reduct has an ill-typed type application

Family 2 of `member`: the redex body contains `x_k [TVar y]` with `y` an inner reference
(`badTypeArg`). The buggy substitution turns the argument into `TVar (y - 1)`, while the head
`x_k` keeps a type that promotes to `∀ X <: TVar z. _` with `z ≠ y - 1`; binder `y - 1` has a
non-variable bound, so `TVar (y - 1) <: TVar z` fails (`not_sub_tvar_of_bound`) and the buggy
checker rejects the reduct at every fuel (`badTypeArg_none`).

`BodyEnv` relates the input's environment at a position of the body (`e'`) to the reduct's (`e`):
the redex binder is removed and the body's binders are substituted with the buggy `tsubst`. Where
`badTypeArg` records an annotation or bound as clean, the buggy and correct substitutions agree
there (`tsubst_clean`), so variable types and bounds are the correct substitution of the input's
(`BodyEnv.getVar`, `BodyEnv.getBound_clean`).
-/

namespace SystemF.Claims.tsubst_tvar_over_shift
open SystemF Typ Term Env

/-- The reduct's environment `e` at a position of the redex body, against the input's `e'`;
`bs` / `vs` are the lists `badTypeArg` keeps (bounds and annotations with their cleanliness). -/
inductive BodyEnv : Nat → Typ → List (Typ × Bool) → List Bool → Env → Env → Prop where
  | here {e : Env} {B P : Typ} : BodyEnv 0 P [] [] (EBound e B) e
  | var {k : Nat} {P : Typ} {bs : List (Typ × Bool)} {vs : List Bool} {e' e : Env} (T : Typ) :
      BodyEnv k P bs vs e' e →
      BodyEnv k P bs ((!innerRef bs.length T) :: vs) (EVar e' T)
        (EVar e (Sb_tsubst_tvar_over_shift.tsubst T k P))
  | bound {k : Nat} {P : Typ} {bs : List (Typ × Bool)} {vs : List Bool} {e' e : Env} (T : Typ) :
      BodyEnv k P bs vs e' e →
      BodyEnv (k + 1) (Impl.tshift 0 P) ((T, !innerRef bs.length T) :: bs) vs (EBound e' T)
        (EBound e (Sb_tsubst_tvar_over_shift.tsubst T k P))

theorem BodyEnv.len {k : Nat} {P : Typ} {bs : List (Typ × Bool)} {vs : List Bool} {e' e : Env}
    (h : BodyEnv k P bs vs e' e) : bs.length = k := by
  induction h with
  | here => rfl
  | var _ _ ih => exact ih
  | bound _ _ ih => simp [ih]

theorem BodyEnv.getVar {k : Nat} {P : Typ} {bs : List (Typ × Bool)} {vs : List Bool} {e' e : Env}
    (h : BodyEnv k P bs vs e' e) (x : Nat) (hx : vs.getD x true = true) :
    Impl.getVar e x = (Impl.getVar e' x).map (fun U => Impl.tsubst U k P) := by
  induction h generalizing x with
  | here =>
    simp only [Lib.getVar_ebound, Option.map_map]
    rw [show ((fun U => Impl.tsubst U 0 _) ∘ Impl.tshift 0) = id from
      funext fun U => Lib.tsubst_tshift_cancel U 0 _]
    simp
  | @var k P bs vs e' e T h ih =>
    cases x with
    | zero =>
      simp only [List.getD_cons_zero, Bool.not_eq_true'] at hx
      rw [h.len] at hx
      simp [tsubst_clean P hx]
    | succ x => exact ih x (by simpa using hx)
  | @bound k P bs vs e' e T _ ih =>
    simp only [Lib.getVar_ebound, ih x hx, Option.map_map]
    congr 1
    funext U
    simp only [Function.comp, Lib.tsubst_tshift_zero]

theorem BodyEnv.getBound_clean {k : Nat} {P : Typ} {bs : List (Typ × Bool)} {vs : List Bool}
    {e' e : Env} (h : BodyEnv k P bs vs e' e) (w : Nat) (hw : w < k)
    (hc : (bs[w]?.map Prod.snd).getD false = true) :
    Impl.getBound e w = (Impl.getBound e' w).map (fun U => Impl.tsubst U k P) := by
  induction h generalizing w with
  | here => omega
  | var _ _ ih => simp only [Lib.getBound_evar]; exact ih w hw hc
  | @bound k P bs vs e' e T h ih =>
    cases w with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some,
        Bool.not_eq_true'] at hc
      rw [h.len] at hc
      simp [tsubst_clean P hc, Lib.tsubst_tshift_zero]
    | succ w =>
      simp only [List.getElem?_cons_succ] at hc
      simp only [Lib.getBound_ebound_succ, ih w (by omega) hc, Option.map_map]
      congr 1
      funext U
      simp only [Function.comp, Lib.tsubst_tshift_zero]

theorem BodyEnv.getBound_nonVar {k : Nat} {P : Typ} {bs : List (Typ × Bool)} {vs : List Bool}
    {e' e : Env} (h : BodyEnv k P bs vs e' e) (w : Nat) (hw : w < k)
    (hn : nonVarBound (bs[w]?.map Prod.fst) = true) :
    ∀ U, Impl.getBound e w = some U → ∀ v, U ≠ TVar v := by
  induction h generalizing w with
  | here => omega
  | var _ _ ih => simp only [Lib.getBound_evar]; exact ih w hw hn
  | @bound k P bs vs e' e T h ih =>
    intro U hU
    cases w with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.map_some] at hn
      simp only [Lib.getBound_ebound_zero, Option.some.injEq] at hU
      subst hU
      exact nonVar_tshift (nonVar_tsubst (nonVarBound_some hn) k P).2 0
    | succ w =>
      simp only [List.getElem?_cons_succ] at hn
      simp only [Lib.getBound_ebound_succ, Option.map_eq_some_iff] at hU
      obtain ⟨U', hU', rfl⟩ := hU
      exact nonVar_tshift (ih w (by omega) hn U' hU') 0

/-! ## The buggy checker on type applications and variables -/

theorem getTyp_tapp_some {n : Nat} {e : Env} {t : Term} {T X : Typ}
    (h : Sb_tsubst_tvar_over_shift.getTyp n e (TApp t T) = some X) :
    ∃ ty1 a b, Sb_tsubst_tvar_over_shift.getTyp n e t = some ty1 ∧
      Impl.promoteTVar n e ty1 = some (All a b) ∧ Impl.subCheck n e T a = true ∧
      X = Sb_tsubst_tvar_over_shift.tsubst b 0 T := by
  simp only [Sb_tsubst_tvar_over_shift.getTyp] at h
  split at h
  · rename_i ty1 h1
    split at h
    · rename_i a b hp
      split at h
      · rename_i hs
        simp only [Option.some.injEq] at h
        rw [Bridge.promoteTVar_eq] at hp
        rw [Bridge.subCheck_eq] at hs
        exact ⟨ty1, a, b, h1, hp, hs, h.symm⟩
      · simp at h
    · simp at h
  · simp at h

theorem getTyp_var_some {n : Nat} {e : Env} {x : Nat} {T : Typ}
    (h : Sb_tsubst_tvar_over_shift.getTyp n e (Var x) = some T) : Impl.getVar e x = some T := by
  simp only [Sb_tsubst_tvar_over_shift.getTyp, Bridge.wfEnv_eq, Bridge.getVar_eq] at h
  split at h
  · exact h
  · simp at h

/-! ## The ill-typed type application -/

/-- The bad type application itself: its head promotes to `∀ X <: TVar z. _`, its argument is
`TVar (y - 1)` with a non-variable bound, and `z ≠ y - 1`. -/
theorem tapp_none {n : Nat} {e : Env} {k' m z : Nat} (hmz : m ≠ z)
    (hb : ∀ U, Impl.getBound e m = some U → ∀ v, U ≠ TVar v)
    (hhead : ∀ ty1, Impl.getVar e k' = some ty1 → ∀ a b, Lib.Promote e ty1 (All a b) → a = TVar z) :
    Sb_tsubst_tvar_over_shift.getTyp n e (TApp (Var k') (TVar m)) = none := by
  cases hX : Sb_tsubst_tvar_over_shift.getTyp n e (TApp (Var k') (TVar m)) with
  | none => rfl
  | some X =>
    exfalso
    obtain ⟨ty1, a, b, h1, hp, hs, _⟩ := getTyp_tapp_some hX
    have ha := hhead ty1 (getTyp_var_some h1) a b (Lib.promote_of_promoteTVar hp)
    subst ha
    exact not_sub_tvar_of_bound hmz hb (Lib.sub_of_subCheck hs)

theorem badTypeArg_none (t : Term) : ∀ {k : Nat} {P : Typ} {bs : List (Typ × Bool)}
    {vs : List Bool} {e' e : Env}, BodyEnv k P bs vs e' e → badTypeArg e' bs vs t = true →
    ∀ n, Sb_tsubst_tvar_over_shift.getTyp n e (Sb_tsubst_tvar_over_shift.substTyp t k P) = none := by
  induction t with
  | Var _ => intro k P bs vs e' e _ hb; simp [badTypeArg] at hb
  | Abs D b ih =>
    intro k P bs vs e' e hE hb n
    simp only [badTypeArg] at hb
    simp [Sb_tsubst_tvar_over_shift.substTyp, Sb_tsubst_tvar_over_shift.getTyp,
      ih (BodyEnv.var D hE) hb n]
  | App f a ihf iha =>
    intro k P bs vs e' e hE hb n
    simp only [badTypeArg, Bool.or_eq_true] at hb
    simp only [Sb_tsubst_tvar_over_shift.substTyp, Sb_tsubst_tvar_over_shift.getTyp]
    rcases hb with hb | hb
    · simp [ihf hE hb n]
    · simp only [iha hE hb n]
      split <;> try rfl
      split <;> rfl
  | TAbs E b ih =>
    intro k P bs vs e' e hE hb n
    simp only [badTypeArg] at hb
    have := ih (BodyEnv.bound E hE) hb n
    simp only [Sb_tsubst_tvar_over_shift.substTyp, Sb_tsubst_tvar_over_shift.getTyp,
      Bridge.tshift_eq, Nat.add_comm 1 k, this]
  | TApp f T ih =>
    intro k P bs vs e' e hE hb n
    have hrest : badTypeArg e' bs vs f = true →
        Sb_tsubst_tvar_over_shift.getTyp n e
          (Sb_tsubst_tvar_over_shift.substTyp (TApp f T) k P) = none := by
      intro hf
      simp [Sb_tsubst_tvar_over_shift.substTyp, Sb_tsubst_tvar_over_shift.getTyp, ih hE hf n]
    cases f with
    | Var k' =>
      cases T with
      | TVar y =>
        simp only [badTypeArg, Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hb
        rw [hE.len] at h2
        have hsub : Sb_tsubst_tvar_over_shift.tsubst (TVar y) k P = TVar (y - 1) := by
          simp [Sb_tsubst_tvar_over_shift.tsubst, h2]
        simp only [Sb_tsubst_tvar_over_shift.substTyp, hsub]
        have hbound := hE.getBound_nonVar (y - 1) (by omega) h3
        split at h5
        · -- `x_k : ∀ X <: TVar z. _`
          rename_i z R heq
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h5
          rw [hE.len] at h5
          refine tapp_none (Ne.symm h5.2) hbound fun ty1 hty1 a b hp => ?_
          rw [hE.getVar k' h4, getTyp_var_some heq] at hty1
          simp only [Option.map_some, Option.some.injEq] at hty1
          subst hty1
          have : Impl.tsubst (All (TVar z) R) k P = All (TVar z) (Impl.tsubst R (k + 1)
              (Impl.tshift 0 P)) := by
            simp [Impl.tsubst, h5.1, Nat.add_comm 1 k]
          rw [this] at hp
          cases Lib.Promote.all_eq hp; rfl
        · -- `x_k : TVar w` with `w <: ∀ X <: TVar z. _`
          rename_i w heq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
          obtain ⟨⟨hw, hwc⟩, h6⟩ := h5
          rw [hE.len] at hw
          rw [Bridge.getBound_eq] at h6
          split at h6
          · rename_i z R hbw
            simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h6
            rw [hE.len] at h6
            refine tapp_none (Ne.symm h6.2) hbound fun ty1 hty1 a b hp => ?_
            rw [hE.getVar k' h4, getTyp_var_some heq] at hty1
            simp only [Option.map_some, Option.some.injEq] at hty1
            subst hty1
            have hw' : Impl.tsubst (TVar w) k P = TVar w := by simp [Impl.tsubst, hw]
            rw [hw'] at hp
            cases hp with
            | tvar hU hpU =>
              rw [hE.getBound_clean w hw hwc, hbw] at hU
              simp only [Option.map_some, Option.some.injEq] at hU
              subst hU
              have : Impl.tsubst (All (TVar z) R) k P = All (TVar z) (Impl.tsubst R (k + 1)
                  (Impl.tshift 0 P)) := by
                simp [Impl.tsubst, h6.1, Nat.add_comm 1 k]
              rw [this] at hpU
              cases Lib.Promote.all_eq hpU; rfl
          · simp at h6
        · simp at h5
      | _ => simp [badTypeArg] at hb
    | _ => exact hrest (by simpa [badTypeArg] using hb)

/-- Family 2 at the redex: the buggy checker rejects the reduct of the body at every fuel. -/
theorem typeArgBreaks_none {e : Env} {B : Typ} {body : Term} (A : Typ)
    (h : typeArgBreaks e B body = true) (n : Nat) :
    Sb_tsubst_tvar_over_shift.getTyp n e (Sb_tsubst_tvar_over_shift.substTyp body 0 A) = none := by
  simp only [typeArgBreaks, Bool.and_eq_true] at h
  exact badTypeArg_none body (BodyEnv.here (e := e) (B := B) (P := A)) h.2 n

end SystemF.Claims.tsubst_tvar_over_shift
