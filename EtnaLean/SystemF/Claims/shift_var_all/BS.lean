import EtnaLean.SystemF.Claims.shift_var_all.BSWalk
/-!
# SystemF/shift_var_all: bug soundness (BS), PROVED

`bs_proved : ∀ x, Valid x → member x = true → ¬ P x`. The body walk (`bodyWalk`, b's `bodyBad`)
and the walk to the bad redex (`badSite_wit`, b's `badSite`) give a witness `WitL` in the buggy
reduct `sRed x.t`, which is then untypeable; the buggy checker is the base checker
(`Bridge.lean`), so `typeCheck` rejects the reduct whatever its fuel.
-/

namespace SystemF.Claims.shift_var_all
open SystemF Typ Term Env SystemF.Impl SystemF.Lib

/-! ## Inside the body, down to the redex variable -/

theorem bodyWalk (a : Term) (e : Env) (fl : List (Option Typ)) (ha : TypedSome e a) :
    ∀ (s : Term) (es : Env) (fls : List (Option Typ)) (bs : List (Typ × Env × List (Option Typ)))
      (E : Env) (m : Nat),
      TypedSome es s → VIns bs.length E es → JEnv e (flagsOf fl) m E (flagsOf fls) →
      RobustAt bs 0 es (flagsOf fls) →
      bodyBad a e fl es fls bs s = true →
      WitL E (flagsOf fls)
        (Sb_shift_var_all.subst (sRed s) bs.length (trm bs.length m 0 (sRed a))) bs.length
  | Var y, es, fls, bs, E, m, _, hv, hj, hr, h => by
    have h' : (y == bs.length && decide (bs.length > 0) && argBad bs e fl [] a) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
    obtain ⟨⟨rfl, _⟩, hb⟩ := h'
    simp only [sRed_var, sbSubst_var, Nat.lt_irrefl, ↓reduceIte]
    have hbs : RobustAt bs ([] : List (Typ × Env × List (Option Typ))).length E (flagsOf fls) := by
      intro j C0 ec flc hj'
      obtain ⟨C, h1, h2⟩ := hr j C0 ec flc hj'
      have hjl : j < bs.length := (List.getElem?_eq_some_iff.1 hj').1
      refine ⟨C, ?_, fun b hr' => ?_⟩
      · simp only [List.length_nil, Nat.zero_add] at h1 ⊢
        rw [← hv.getVar_lt hjl]; exact h1
      simpa using (hv.tren_symm (flagsOf fls)).robust (h2 b hr')
    have := argWalk bs m e (flagsOf fl) E (flagsOf fls) a 0 e fl E (flagsOf fls) [] ha
      (AEnv.base hj) (fun i _ _ _ hi => by simp at hi) hbs hb
    simpa using this
  | Abs T t, es, fls, bs, E, m, ht, hv, hj, hr, h => by
    have h' : bodyBad a e fl (EVar es T) fls ((T, es, fls) :: bs) t = true := h
    rw [sRed_abs, sbSubst_abs, trm_succ_d]
    refine WitL.abs ?_
    exact bodyWalk a e fl ha t (EVar es T) fls ((T, es, fls) :: bs) (EVar E T) m ht.abs
      (VIns.var T hv) (JEnv.var T hj) (hr.cons T T es fls (fun b hr' => hr')) h'
  | App (Abs T2 b2) a', es, fls, bs, E, m, ht, hv, hj, hr, h => by
    have h' : (topUse b2 0 && bodyBad a e fl es fls bs a') = true := h
    simp only [Bool.and_eq_true] at h'
    have hw := bodyWalk a e fl ha a' es fls bs E m ht.appR hv hj hr h'.2
    rw [sRed_beta]
    obtain ⟨Γ, hΓ⟩ := (topUse_topPos b2 0 h'.1).place (sRed a')
    have hΓ' := hΓ.sbSubst bs.length (trm bs.length m 0 (sRed a))
    rw [sbSubst_shiftTypN_zero] at hΓ'
    exact WitL.of_topAt hΓ' (hw.shiftTypN_zero Γ)
  | App (Var k) t2, es, fls, bs, E, m, ht, hv, hj, hr, h =>
    bodyWalk_app (by simp) (bodyWalk a e fl ha _ es fls bs E m ht.appL hv hj hr)
      (bodyWalk a e fl ha t2 es fls bs E m ht.appR hv hj hr) h
  | App (App u w) t2, es, fls, bs, E, m, ht, hv, hj, hr, h =>
    bodyWalk_app (by simp) (bodyWalk a e fl ha _ es fls bs E m ht.appL hv hj hr)
      (bodyWalk a e fl ha t2 es fls bs E m ht.appR hv hj hr) h
  | App (TAbs T u) t2, es, fls, bs, E, m, ht, hv, hj, hr, h =>
    bodyWalk_app (by simp) (bodyWalk a e fl ha _ es fls bs E m ht.appL hv hj hr)
      (bodyWalk a e fl ha t2 es fls bs E m ht.appR hv hj hr) h
  | App (TApp u T) t2, es, fls, bs, E, m, ht, hv, hj, hr, h =>
    bodyWalk_app (by simp) (bodyWalk a e fl ha _ es fls bs E m ht.appL hv hj hr)
      (bodyWalk a e fl ha t2 es fls bs E m ht.appR hv hj hr) h
  | TAbs T t, es, fls, bs, E, m, ht, hv, hj, hr, h => by
    have h' : bodyBad a e fl (EBound es T) (none :: fls) bs t = true := h
    rw [sRed_tabs, sbSubst_tabs, trm_succ_m]
    refine WitL.tabs ?_
    have := bodyWalk a e fl ha t (EBound es T) (none :: fls) bs (EBound E T) (m + 1) ht.tabs
      (VIns.bound T hv) (by rw [flagsOf_none]; exact JEnv.bound T none hj)
      (by rw [flagsOf_none]; exact hr.ebound T none) h'
    rwa [flagsOf_none] at this
  | TApp (TAbs Q t) U, es, fls, bs, E, m, ht, hv, hj, hr, h => by
    have h' : bodyBad a e fl (EBound es Q) (some U :: fls) bs t = true := h
    rw [sRed_tbeta', sbSubst_substTyp, trm_succ_m]
    have hw := bodyWalk a e fl ha t (EBound es Q) (some U :: fls) bs (EBound E Q) (m + 1)
      ht.tapp.tabs (VIns.bound Q hv) (by rw [flagsOf_some]; exact JEnv.bound Q _ hj)
      (by rw [flagsOf_some]; exact hr.ebound Q _) h'
    rw [flagsOf_some] at hw
    have hs : HeadSub E U Q := by
      simpa using (hv.tren_symm (flagsOf fls)).headSub (HeadSub.of_sub ht.tbeta_sub)
    exact hw.tsub (TSub.here hs (fun hU => beq_top hU))
  | TApp (Var k) U, es, fls, bs, E, m, ht, hv, hj, hr, h => by
    rw [sRed_tapp (by simp), sbSubst_tapp]
    exact WitL.tappH _ (bodyWalk a e fl ha _ es fls bs E m ht.tapp hv hj hr h)
  | TApp (Abs T u) U, es, fls, bs, E, m, ht, hv, hj, hr, h => by
    rw [sRed_tapp (by simp), sbSubst_tapp]
    exact WitL.tappH _ (bodyWalk a e fl ha _ es fls bs E m ht.tapp hv hj hr h)
  | TApp (App u w) U, es, fls, bs, E, m, ht, hv, hj, hr, h => by
    rw [sRed_tapp (by simp), sbSubst_tapp]
    exact WitL.tappH _ (bodyWalk a e fl ha _ es fls bs E m ht.tapp hv hj hr h)
  | TApp (TApp u T) U, es, fls, bs, E, m, ht, hv, hj, hr, h => by
    rw [sRed_tapp (by simp), sbSubst_tapp]
    exact WitL.tappH _ (bodyWalk a e fl ha _ es fls bs E m ht.tapp hv hj hr h)
where
  bodyWalk_app {es fls bs E m} {t1 t2 : Term} (h1 : ∀ T b, t1 ≠ Abs T b)
      (ih1 : bodyBad a e fl es fls bs t1 = true → WitL E (flagsOf fls)
        (Sb_shift_var_all.subst (sRed t1) bs.length (trm bs.length m 0 (sRed a))) bs.length)
      (ih2 : bodyBad a e fl es fls bs t2 = true → WitL E (flagsOf fls)
        (Sb_shift_var_all.subst (sRed t2) bs.length (trm bs.length m 0 (sRed a))) bs.length)
      (h : (bodyBad a e fl es fls bs t1 || bodyBad a e fl es fls bs t2) = true) :
      WitL E (flagsOf fls)
        (Sb_shift_var_all.subst (sRed (App t1 t2)) bs.length (trm bs.length m 0 (sRed a)))
        bs.length := by
    rw [sRed_app h1, sbSubst_app]
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact WitL.appL _ (ih1 h)
    · exact WitL.appR _ (ih2 h)

/-! ## From the input down to the bad redex -/

theorem badSite_wit :
    ∀ (t : Term) (e : Env) (fl : List (Option Typ)), TypedSome e t → badSite e fl t = true →
      WitL e (flagsOf fl) (sRed t) 0
  | Var _, _, _, _, h => by simp [badSite] at h
  | Abs T t, e, fl, ht, h => by
    rw [sRed_abs]; exact WitL.abs ((badSite_wit t _ fl ht.abs h).mono (Nat.zero_le _))
  | App (Abs T b) a, e, fl, ht, h => by
    have h' : (bodyBad a e fl (EVar e T) fl [] b || badSite (EVar e T) fl b ||
        (topUse b 0 && badSite e fl a)) = true := h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h'
    rw [sRed_beta]
    rcases h' with (h' | h') | h'
    · have := bodyWalk a e fl ht.appR b (EVar e T) fl [] e 0 ht.appL.abs VIns.here JEnv.refl
        (fun i _ _ _ hi => by simp at hi) h'
      simpa [trm, incN, shiftTypN] using this
    · exact (badSite_wit b _ fl ht.appL.abs h').vdel0 VIns.here _
    · obtain ⟨Γ, hΓ⟩ := (topUse_topPos b 0 h'.1).place (sRed a)
      exact WitL.of_topAt hΓ ((badSite_wit a e fl ht.appR h'.2).shiftTypN_zero Γ)
  | App (Var k) t2, e, fl, ht, h =>
    badSite_wit_app (by simp) (badSite_wit _ e fl ht.appL) (badSite_wit t2 e fl ht.appR) h
  | App (App u w) t2, e, fl, ht, h =>
    badSite_wit_app (by simp) (badSite_wit _ e fl ht.appL) (badSite_wit t2 e fl ht.appR) h
  | App (TAbs T u) t2, e, fl, ht, h =>
    badSite_wit_app (by simp) (badSite_wit _ e fl ht.appL) (badSite_wit t2 e fl ht.appR) h
  | App (TApp u T) t2, e, fl, ht, h =>
    badSite_wit_app (by simp) (badSite_wit _ e fl ht.appL) (badSite_wit t2 e fl ht.appR) h
  | TAbs T t, e, fl, ht, h => by
    rw [sRed_tabs]
    have := badSite_wit t (EBound e T) (none :: fl) ht.tabs h
    rw [flagsOf_none] at this
    exact WitL.tabs this
  | TApp (TAbs Q t) U, e, fl, ht, h => by
    rw [sRed_tbeta']
    have := badSite_wit t (EBound e Q) (some U :: fl) ht.tapp.tabs h
    rw [flagsOf_some] at this
    exact this.tsub (TSub.here (HeadSub.of_sub ht.tbeta_sub) (fun hU => beq_top hU))
  | TApp (Var k) U, e, fl, ht, h => by simp [badSite] at h
  | TApp (Abs T u) U, e, fl, ht, h => by
    rw [sRed_tapp (by simp)]; exact WitL.tappH _ (badSite_wit _ e fl ht.tapp h)
  | TApp (App u w) U, e, fl, ht, h => by
    rw [sRed_tapp (by simp)]; exact WitL.tappH _ (badSite_wit _ e fl ht.tapp h)
  | TApp (TApp u T) U, e, fl, ht, h => by
    rw [sRed_tapp (by simp)]; exact WitL.tappH _ (badSite_wit _ e fl ht.tapp h)
where
  badSite_wit_app {e fl} {t1 t2 : Term} (h1 : ∀ T b, t1 ≠ Abs T b)
      (ih1 : badSite e fl t1 = true → WitL e (flagsOf fl) (sRed t1) 0)
      (ih2 : badSite e fl t2 = true → WitL e (flagsOf fl) (sRed t2) 0)
      (h : (badSite e fl t1 || badSite e fl t2) = true) :
      WitL e (flagsOf fl) (sRed (App t1 t2)) 0 := by
    rw [sRed_app h1]
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact WitL.appL _ (ih1 h)
    · exact WitL.appR _ (ih2 h)

/-! ## BS -/

/-- A member's buggy local reduct is untypeable. -/
theorem member_sRed_untyped (x : Input) (hv : Valid x) (hm : member x = true) :
    ∃ ty, Impl.getTyp 40 .Empty x.t = some ty ∧ Typed .Empty x.t ty ∧
      ∀ T, ¬ Typed .Empty (sRed x.t) T := by
  unfold Valid at hv
  rw [getTyp_eq] at hv
  obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.1 hv
  have ht := typed_of_getTyp hty
  have hw := badSite_wit x.t .Empty [] ⟨ty, ht⟩ hm
  exact ⟨ty, hty, ht, hw.untyped (by simp [flagsOf])⟩

/-- **BS, PROVED**: every valid member of b fails P. -/
theorem bs_proved (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  obtain ⟨ty, hty, ht, hu⟩ := member_sRed_untyped x hv hm
  unfold P Etna.Holds SpecSb_shift_var_all.prop_SinglePreserve
  rw [getTyp_eq, hty]
  simp only [ne_eq, Option.some.injEq, Bool.not_eq_false]
  cases hp : Sb_shift_var_all.pstep x.t with
  | none =>
    have : sRed x.t = x.t := by simp only [sRed, hp]; rfl
    exact absurd ht (this ▸ hu ty)
  | some t' =>
    have hr : sRed x.t = t' := sRed_of_some hp
    simp only [SpecLibSb_shift_var_all.mtypeCheck, typeCheck_eq, Impl.typeCheck]
    cases hg : Impl.getTyp 1000 .Empty t' with
    | none => simp
    | some T' => exact absurd (typed_of_getTyp hg) (hr ▸ hu T')

end SystemF.Claims.shift_var_all
