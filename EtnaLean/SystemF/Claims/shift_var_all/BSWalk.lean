import EtnaLean.SystemF.Claims.shift_var_all.BSWit
/-!
# SystemF/shift_var_all, BS: b's members step to untypeable terms

Three walks follow b's definitions over the input and build a `WitL` for the buggy local reduct
`sRed`:

* `argWalk` (b's `argBad`): inside the argument `a` of the bad redex. The reduct of `a` reaches the
  substituted occurrence as `trm d m 0 (sRed a)`: the buggy shift has added `d` (the λs of the
  body above the occurrence) to every variable, so `App (Var k) _` with `k` bound inside `a` has
  become `App (Var (k + d)) _`, whose binder is the one b's `capturedWrong` reads (`as ++ bs`).
  `AEnv` relates the input environment to the reduct's.
* `bodyWalk` (b's `bodyBad`): inside the body, down to the occurrence of the redex variable.
* `badSite_wit` (b's `badSite`): from the input down to the bad redex.

Type-application redexes on the way are handled by `WitL.tsub` with the instantiation's `Sub`
from the input's typing; redexes whose body uses its variable under no λ (`topUse`) place their
argument at a `TopAt` position.
-/

namespace SystemF.Claims.shift_var_all
open SystemF Typ Term Env SystemF.Impl SystemF.Lib

/-! ## Typing of the input's subterms -/

/-- `t` is typed in `e`. -/
def TypedSome (e : Env) (t : Term) : Prop := ∃ T, Typed e t T

theorem TypedSome.abs {e : Env} {T : Typ} {t : Term} (h : TypedSome e (Abs T t)) :
    TypedSome (EVar e T) t := by
  obtain ⟨_, h⟩ := h; cases h with | abs h => exact ⟨_, h⟩

theorem TypedSome.appL {e : Env} {t1 t2 : Term} (h : TypedSome e (App t1 t2)) : TypedSome e t1 := by
  obtain ⟨_, h⟩ := h; cases h with | app h _ _ _ => exact ⟨_, h⟩

theorem TypedSome.appR {e : Env} {t1 t2 : Term} (h : TypedSome e (App t1 t2)) : TypedSome e t2 := by
  obtain ⟨_, h⟩ := h; cases h with | app _ _ h _ => exact ⟨_, h⟩

theorem TypedSome.tabs {e : Env} {T : Typ} {t : Term} (h : TypedSome e (TAbs T t)) :
    TypedSome (EBound e T) t := by
  obtain ⟨_, h⟩ := h; cases h with | tabs h => exact ⟨_, h⟩

theorem TypedSome.tapp {e : Env} {t : Term} {U : Typ} (h : TypedSome e (TApp t U)) :
    TypedSome e t := by
  obtain ⟨_, h⟩ := h; cases h with | tapp h _ _ => exact ⟨_, h⟩

/-- A type-application redex instantiates its binder with a subtype of the bound. -/
theorem TypedSome.tbeta_sub {e : Env} {Q U : Typ} {t : Term} (h : TypedSome e (TApp (TAbs Q t) U)) :
    Sub e U Q := by
  obtain ⟨_, h⟩ := h
  cases h with
  | tapp h1 hp hs =>
    cases h1 with
    | tabs _ => cases hp with | other => exact hs

theorem flagsOf_none (fl : List (Option Typ)) : flagsOf (none :: fl) = none :: flagsOf fl := rfl

theorem flagsOf_some (U : Typ) (fl : List (Option Typ)) :
    flagsOf (some U :: fl) = some (U == Top) :: flagsOf fl := rfl

theorem beq_top {U : Typ} (h : (U == Top) = true) : U = Top := by simpa using h

theorem WitL.mono {E : Env} {F : Flags} {s : Term} {L L' : Nat} (h : WitL E F s L) (hL : L ≤ L') :
    WitL E F s L' := by
  obtain ⟨b, k, E', F', n, C, hs, hk, hv, hr⟩ := h
  exact ⟨b, k, E', F', n, C, hs, by omega, hv, hr⟩

/-! ## Robust binders -/

/-- The binders listed in `L` (b's `(annotation, environment, flags)`, innermost first) are the
term binders `off`, `off + 1`, … of `Fs`, with types that are robustly wrong whenever b's
annotation is. -/
def RobustAt (L : List (Typ × Env × List (Option Typ))) (off : Nat) (Fs : Env) (Gs : Flags) : Prop :=
  ∀ i C0 ec flc, L[i]? = some (C0, ec, flc) →
    ∃ C, getVar Fs (off + i) = some C ∧ ∀ b, Robust b ec (flagsOf flc) C0 → Robust b Fs Gs C

theorem RobustAt.evar {L : List (Typ × Env × List (Option Typ))} {off : Nat} {Fs : Env}
    {Gs : Flags} (h : RobustAt L off Fs Gs) (T : Typ) : RobustAt L (off + 1) (EVar Fs T) Gs := by
  intro i C0 ec flc hi
  obtain ⟨C, h1, h2⟩ := h i C0 ec flc hi
  refine ⟨C, by rw [show off + 1 + i = (off + i) + 1 by omega]; exact h1, fun b hr => ?_⟩
  simpa using (TRen.evar Fs Gs T).robust (h2 b hr)

theorem RobustAt.ebound {L : List (Typ × Env × List (Option Typ))} {off : Nat} {Fs : Env}
    {Gs : Flags} (h : RobustAt L off Fs Gs) (T : Typ) (o : Option Bool) :
    RobustAt L off (EBound Fs T) (o :: Gs) := by
  intro i C0 ec flc hi
  obtain ⟨C, h1, h2⟩ := h i C0 ec flc hi
  exact ⟨tshift 0 C, by rw [getVar_ebound, h1]; rfl, fun b hr => (TRen.ebound Fs Gs T o).robust (h2 b hr)⟩

theorem RobustAt.cons {L : List (Typ × Env × List (Option Typ))} {Fs : Env} {Gs : Flags}
    (h : RobustAt L 0 Fs Gs) (T C : Typ) (es : Env) (fl : List (Option Typ))
    (hT : ∀ b, Robust b es (flagsOf fl) T → Robust b Fs Gs C) :
    RobustAt ((T, es, fl) :: L) 0 (EVar Fs C) Gs := by
  intro i C0 ec flc hi
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl, rfl⟩ := hi
    exact ⟨C, rfl, fun b hr => by simpa using (TRen.evar Fs Gs C).robust (hT b hr)⟩
  | succ i =>
    simp only [List.getElem?_cons_succ] at hi
    obtain ⟨C', h1, h2⟩ := (h.evar C) i C0 ec flc hi
    exact ⟨C', by rw [show 0 + (i + 1) = 0 + 1 + i by omega]; exact h1, h2⟩

/-! ## Inside the argument -/

theorem argWalk (bs : List (Typ × Env × List (Option Typ))) (m : Nat) (e : Env) (F : Flags)
    (E : Env) (G : Flags) :
    ∀ (s : Term) (c : Nat) (es : Env) (fl : List (Option Typ)) (Fs : Env) (Gs : Flags)
      (as : List (Typ × Env × List (Option Typ))),
      TypedSome es s → AEnv e F m E G c es (flagsOf fl) Fs Gs →
      RobustAt as 0 Fs Gs → RobustAt bs as.length Fs Gs →
      argBad bs es fl as s = true →
      WitL Fs Gs (trm bs.length m c (sRed s)) (as.length + bs.length)
  | Var _, _, _, _, _, _, _, _, _, _, _, h => by simp [argBad] at h
  | Abs T t, c, es, fl, Fs, Gs, as, ht, ha, has, hbs, h => by
    have h' : argBad bs (EVar es T) fl ((T, es, fl) :: as) t = true := h
    rw [sRed_abs, trm_abs]
    refine WitL.abs ?_
    have := argWalk bs m e F E G t c (EVar es T) fl _ Gs ((T, es, fl) :: as) ht.abs (AEnv.var T ha)
      (has.cons T _ es fl (fun b hr => ha.tren.robust hr))
      (by simpa using hbs.evar (tshiftN m c T)) h'
    simpa [Nat.add_right_comm] using this
  | App (Abs T3 b3) a3, c, es, fl, Fs, Gs, as, ht, ha, has, hbs, h => by
    have h' : (topUse b3 0 && argBad bs es fl as a3) = true := h
    simp only [Bool.and_eq_true] at h'
    have hw := argWalk bs m e F E G a3 c es fl Fs Gs as ht.appR ha has hbs h'.2
    rw [sRed_beta]
    obtain ⟨Γ, hΓ⟩ := (topUse_topPos b3 0 h'.1).place (sRed a3)
    obtain ⟨Γ', hl, hΓ'⟩ := hΓ.trm' bs.length m c
    rw [trm_shiftTypN_zero] at hΓ'
    refine WitL.of_topAt hΓ' ?_
    have := hw.shiftTypN_zero Γ'
    rw [hl] at this ⊢
    exact this
  | App (Var k) u, c, es, fl, Fs, Gs, as, ht, ha, has, hbs, h => by
    have h' : (capturedWrong true bs as k || argBad bs es fl as u) = true := h
    rw [sRed_app (by simp), sRed_var, trm_app, trm_var]
    simp only [Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · simp only [capturedWrong, Bool.and_eq_true, decide_eq_true_eq] at h'
      obtain ⟨hk, hw⟩ := h'
      split at hw
      · rename_i C0 ec flc hget
        obtain ⟨C, hv, hr⟩ := argWalk_captured as bs Fs Gs k C0 ec flc hk hget has hbs
        exact WitL.here_app _ (by omega) hv (hr true (robust_of_wrongHead true C0 ec flc hw))
      · cases hw
    · exact WitL.appR _ (argWalk bs m e F E G u c es fl Fs Gs as ht.appR ha has hbs h')
  | App (App u v) t2, c, es, fl, Fs, Gs, as, ht, ha, has, hbs, h =>
    argWalk_app (by simp) (argWalk bs m e F E G _ c es fl Fs Gs as ht.appL ha has hbs)
      (argWalk bs m e F E G t2 c es fl Fs Gs as ht.appR ha has hbs) h
  | App (TAbs T u) t2, c, es, fl, Fs, Gs, as, ht, ha, has, hbs, h =>
    argWalk_app (by simp) (argWalk bs m e F E G _ c es fl Fs Gs as ht.appL ha has hbs)
      (argWalk bs m e F E G t2 c es fl Fs Gs as ht.appR ha has hbs) h
  | App (TApp u T) t2, c, es, fl, Fs, Gs, as, ht, ha, has, hbs, h =>
    argWalk_app (by simp) (argWalk bs m e F E G _ c es fl Fs Gs as ht.appL ha has hbs)
      (argWalk bs m e F E G t2 c es fl Fs Gs as ht.appR ha has hbs) h
  | TAbs T t, c, es, fl, Fs, Gs, as, ht, ha, has, hbs, h => by
    have h' : argBad bs (EBound es T) (none :: fl) as t = true := h
    rw [sRed_tabs, trm_tabs]
    refine WitL.tabs ?_
    exact argWalk bs m e F E G t (c + 1) (EBound es T) (none :: fl) _ (none :: Gs) as ht.tabs
      (by rw [flagsOf_none]; exact AEnv.bound T none ha) (has.ebound _ none) (hbs.ebound _ none) h'
  | TApp (TAbs Q t) U, c, es, fl, Fs, Gs, as, ht, ha, has, hbs, h => by
    have h' : argBad bs (EBound es Q) (some U :: fl) as t = true := h
    rw [sRed_tbeta', trm_substTyp0]
    have hw := argWalk bs m e F E G t (c + 1) (EBound es Q) (some U :: fl) _ (some (U == Top) :: Gs)
      as ht.tapp.tabs (by rw [flagsOf_some]; exact AEnv.bound Q _ ha) (has.ebound _ _)
      (hbs.ebound _ _) h'
    refine hw.tsub (TSub.here (ha.tren.headSub (HeadSub.of_sub ht.tbeta_sub)) ?_)
    intro hU; rw [beq_top hU]; exact tshiftN_top m c
  | TApp (Var k) U, c, es, fl, Fs, Gs, as, ht, ha, has, hbs, h => by
    have h' : capturedWrong false bs as k = true := h
    rw [sRed_tapp (by simp), sRed_var, trm_tapp, trm_var]
    simp only [capturedWrong, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨hk, hw⟩ := h'
    split at hw
    · rename_i C0 ec flc hget
      obtain ⟨C, hv, hr⟩ := argWalk_captured as bs Fs Gs k C0 ec flc hk hget has hbs
      exact WitL.here_tapp _ (by omega) hv (hr false (robust_of_wrongHead false C0 ec flc hw))
    · cases hw
  | TApp (Abs T u) U, c, es, fl, Fs, Gs, as, ht, ha, has, hbs, h => by
    rw [sRed_tapp (by simp), trm_tapp]
    exact WitL.tappH _ (argWalk bs m e F E G _ c es fl Fs Gs as ht.tapp ha has hbs h)
  | TApp (App u v) U, c, es, fl, Fs, Gs, as, ht, ha, has, hbs, h => by
    rw [sRed_tapp (by simp), trm_tapp]
    exact WitL.tappH _ (argWalk bs m e F E G _ c es fl Fs Gs as ht.tapp ha has hbs h)
  | TApp (TApp u T) U, c, es, fl, Fs, Gs, as, ht, ha, has, hbs, h => by
    rw [sRed_tapp (by simp), trm_tapp]
    exact WitL.tappH _ (argWalk bs m e F E G _ c es fl Fs Gs as ht.tapp ha has hbs h)
where
  argWalk_app {c es fl Fs Gs as} {t1 t2 : Term} (h1 : ∀ T b, t1 ≠ Abs T b)
      (ih1 : argBad bs es fl as t1 = true →
        WitL Fs Gs (trm bs.length m c (sRed t1)) (as.length + bs.length))
      (ih2 : argBad bs es fl as t2 = true →
        WitL Fs Gs (trm bs.length m c (sRed t2)) (as.length + bs.length))
      (h : (argBad bs es fl as t1 || argBad bs es fl as t2) = true) :
      WitL Fs Gs (trm bs.length m c (sRed (App t1 t2))) (as.length + bs.length) := by
    rw [sRed_app h1, trm_app]
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact WitL.appL _ (ih1 h)
    · exact WitL.appR _ (ih2 h)
  /-- The binder b's `capturedWrong` reads is the one `Var (k + d)` names in the reduct. -/
  argWalk_captured (as bs : List (Typ × Env × List (Option Typ))) (Fs : Env) (Gs : Flags)
      (k : Nat) (C0 : Typ) (ec : Env) (flc : List (Option Typ)) (hk : k < as.length)
      (hget : (as ++ bs)[k + bs.length]? = some (C0, ec, flc))
      (has : RobustAt as 0 Fs Gs) (hbs : RobustAt bs as.length Fs Gs) :
      ∃ C, getVar Fs (k + bs.length) = some C ∧
        ∀ b, Robust b ec (flagsOf flc) C0 → Robust b Fs Gs C := by
    by_cases hlt : k + bs.length < as.length
    · rw [List.getElem?_append_left hlt] at hget
      simpa using has _ C0 ec flc hget
    · rw [List.getElem?_append_right (by omega)] at hget
      obtain ⟨C, h1, h2⟩ := hbs _ C0 ec flc hget
      exact ⟨C, by rw [show k + bs.length = as.length + (k + bs.length - as.length) by omega]; exact h1, h2⟩

end SystemF.Claims.shift_var_all
