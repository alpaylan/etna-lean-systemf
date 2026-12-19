import EtnaLean.SystemF.Claims.shift_var_all.BSSyntax
/-!
# SystemF/shift_var_all, BS: a witness of ill-typedness and how the step carries it

`Site E F s b k E' F' n`: `s` (in `E`, flags `F`) has, below `n` term binders, in the environment
`E'` (flags `F'`), a subterm `App (Var k) _` (`b = true`) or `TApp (Var k) _` (`b = false`); every
subterm is typed by `getTyp`, so this one must be. `WitL E F s L`: such a site whose variable has a
`Robust` wrong head and is bound below the `n` binders or among the `L` innermost term binders of
`E` (`k < n + L`). With `F` all `none`, a witness makes `s` untypeable (`WitL.untyped`).

The step's operations carry witnesses: `substTyp` with an instantiation that is a `HeadSub` of
its bound (`WitL.tsub`), `shiftTyp` (`WitL.bins`), `subst` of the innermost term binder
when the witness is local (`WitL.vdel0`), and placement at a `TopAt` position
(`WitL.of_topAt`).
-/

namespace SystemF.Claims.shift_var_all
open SystemF Typ Term Env SystemF.Impl SystemF.Lib

inductive Site : Env → Flags → Term → Bool → Nat → Env → Flags → Nat → Prop where
  | app {E : Env} {F : Flags} (k : Nat) (u : Term) : Site E F (App (Var k) u) true k E F 0
  | tapp {E : Env} {F : Flags} (k : Nat) (U : Typ) : Site E F (TApp (Var k) U) false k E F 0
  | abs {E : Env} {F : Flags} {T : Typ} {t : Term} {b : Bool} {k : Nat} {E' : Env} {F' : Flags}
      {n : Nat} : Site (EVar E T) F t b k E' F' n → Site E F (Abs T t) b k E' F' (n + 1)
  | appL {E : Env} {F : Flags} {t1 : Term} (t2 : Term) {b : Bool} {k : Nat} {E' : Env}
      {F' : Flags} {n : Nat} : Site E F t1 b k E' F' n → Site E F (App t1 t2) b k E' F' n
  | appR {E : Env} {F : Flags} (t1 : Term) {t2 : Term} {b : Bool} {k : Nat} {E' : Env}
      {F' : Flags} {n : Nat} : Site E F t2 b k E' F' n → Site E F (App t1 t2) b k E' F' n
  | tabs {E : Env} {F : Flags} {T : Typ} {t : Term} {b : Bool} {k : Nat} {E' : Env} {F' : Flags}
      {n : Nat} : Site (EBound E T) (none :: F) t b k E' F' n → Site E F (TAbs T t) b k E' F' n
  | tappH {E : Env} {F : Flags} {t : Term} (U : Typ) {b : Bool} {k : Nat} {E' : Env} {F' : Flags}
      {n : Nat} : Site E F t b k E' F' n → Site E F (TApp t U) b k E' F' n

/-- A site whose applied variable has a robustly wrong head, bound below the site's `n` binders
or among the `L` innermost term binders of `E`. -/
def WitL (E : Env) (F : Flags) (s : Term) (L : Nat) : Prop :=
  ∃ b k E' F' n C, Site E F s b k E' F' n ∧ k < n + L ∧ getVar E' k = some C ∧ Robust b E' F' C

/-! ## Wrapping -/

theorem WitL.abs {E : Env} {F : Flags} {T : Typ} {t : Term} {L : Nat}
    (h : WitL (EVar E T) F t (L + 1)) : WitL E F (Abs T t) L := by
  obtain ⟨b, k, E', F', n, C, hs, hk, hv, hr⟩ := h
  exact ⟨b, k, E', F', n + 1, C, Site.abs hs, by omega, hv, hr⟩

theorem WitL.appL {E : Env} {F : Flags} {t1 : Term} (t2 : Term) {L : Nat} (h : WitL E F t1 L) :
    WitL E F (App t1 t2) L := by
  obtain ⟨b, k, E', F', n, C, hs, hk, hv, hr⟩ := h
  exact ⟨b, k, E', F', n, C, Site.appL _ hs, hk, hv, hr⟩

theorem WitL.appR {E : Env} {F : Flags} (t1 : Term) {t2 : Term} {L : Nat} (h : WitL E F t2 L) :
    WitL E F (App t1 t2) L := by
  obtain ⟨b, k, E', F', n, C, hs, hk, hv, hr⟩ := h
  exact ⟨b, k, E', F', n, C, Site.appR _ hs, hk, hv, hr⟩

theorem WitL.tabs {E : Env} {F : Flags} {T : Typ} {t : Term} {L : Nat}
    (h : WitL (EBound E T) (none :: F) t L) : WitL E F (TAbs T t) L := by
  obtain ⟨b, k, E', F', n, C, hs, hk, hv, hr⟩ := h
  exact ⟨b, k, E', F', n, C, Site.tabs hs, hk, hv, hr⟩

theorem WitL.tappH {E : Env} {F : Flags} {t : Term} (U : Typ) {L : Nat} (h : WitL E F t L) :
    WitL E F (TApp t U) L := by
  obtain ⟨b, k, E', F', n, C, hs, hk, hv, hr⟩ := h
  exact ⟨b, k, E', F', n, C, Site.tappH _ hs, hk, hv, hr⟩

theorem WitL.here_app {E : Env} {F : Flags} {k L : Nat} {C : Typ} (u : Term) (hk : k < L)
    (hv : getVar E k = some C) (hr : Robust true E F C) : WitL E F (App (Var k) u) L :=
  ⟨true, k, E, F, 0, C, Site.app k u, by omega, hv, hr⟩

theorem WitL.here_tapp {E : Env} {F : Flags} {k L : Nat} {C : Typ} (U : Typ) (hk : k < L)
    (hv : getVar E k = some C) (hr : Robust false E F C) : WitL E F (TApp (Var k) U) L :=
  ⟨false, k, E, F, 0, C, Site.tapp k U, by omega, hv, hr⟩

/-! ## `shiftTyp` -/

theorem Site.bins {E : Env} {F : Flags} {s : Term} {b : Bool} {k : Nat} {E1 : Env}
    {F1 : Flags} {n : Nat} (h : Site E F s b k E1 F1 n) :
    ∀ {o : Option Bool} {j : Nat} {E' : Env} {F' : Flags}, BIns o j E F E' F' →
      ∃ E1' F1' j', Site E' F' (shiftTyp j s) b k E1' F1' n ∧ BIns o j' E1 F1 E1' F1' := by
  induction h with
  | app k u => intro o j E' F' hb; exact ⟨_, _, _, Site.app k _, hb⟩
  | tapp k U => intro o j E' F' hb; exact ⟨_, _, _, Site.tapp k _, hb⟩
  | @abs E F T t b k E1 F1 n _ ih =>
    intro o j E' F' hb
    obtain ⟨E1', F1', j', h1, h2⟩ := ih (BIns.var T hb)
    exact ⟨E1', F1', j', by rw [shiftTyp_abs]; exact Site.abs h1, h2⟩
  | appL t2 _ ih =>
    intro o j E' F' hb
    obtain ⟨E1', F1', j', h1, h2⟩ := ih hb
    exact ⟨E1', F1', j', by rw [shiftTyp_app]; exact Site.appL _ h1, h2⟩
  | appR t1 _ ih =>
    intro o j E' F' hb
    obtain ⟨E1', F1', j', h1, h2⟩ := ih hb
    exact ⟨E1', F1', j', by rw [shiftTyp_app]; exact Site.appR _ h1, h2⟩
  | @tabs E F T t b k E1 F1 n _ ih =>
    intro o j E' F' hb
    obtain ⟨E1', F1', j', h1, h2⟩ := ih (BIns.bound T none hb)
    exact ⟨E1', F1', j', by rw [shiftTyp_tabs]; exact Site.tabs h1, h2⟩
  | tappH U _ ih =>
    intro o j E' F' hb
    obtain ⟨E1', F1', j', h1, h2⟩ := ih hb
    exact ⟨E1', F1', j', by rw [shiftTyp_tapp]; exact Site.tappH _ h1, h2⟩

theorem WitL.bins {E : Env} {F : Flags} {s : Term} {L : Nat} (h : WitL E F s L)
    {o : Option Bool} {j : Nat} {E' : Env} {F' : Flags} (hb : BIns o j E F E' F') :
    WitL E' F' (shiftTyp j s) L := by
  obtain ⟨b, k, E1, F1, n, C, hs, hk, hv, hr⟩ := h
  obtain ⟨E1', F1', j', h1, h2⟩ := hs.bins hb
  exact ⟨b, k, E1', F1', n, tshift j' C, h1, hk, by rw [h2.getVar, hv]; rfl, h2.tren.robust hr⟩

/-- `Γ`'s bounds as type binders on top of `E`, outermost first. -/
def extB : Env → List Typ → Env
  | E, [] => E
  | E, T :: Γ => extB (EBound E T) Γ

theorem WitL.shiftTypN_zero {E : Env} {F : Flags} {s : Term} {L : Nat} (h : WitL E F s L)
    (Γ : List Typ) :
    WitL (extB E Γ) (List.replicate Γ.length none ++ F) (shiftTypN Γ.length 0 s) L := by
  induction Γ generalizing E F s with
  | nil => exact h
  | cons T Γ ih =>
    have h1 : WitL (EBound E T) (none :: F) (shiftTyp 0 s) L := h.bins BIns.here
    have := ih h1
    rw [List.length_cons, shiftTypN_succ', List.replicate_succ', List.append_assoc]
    exact this

theorem WitL.of_topAt {s r : Term} {Γ : List Typ} (ht : TopAt s r Γ) :
    ∀ {E : Env} {F : Flags} {L : Nat},
      WitL (extB E Γ) (List.replicate Γ.length none ++ F) r L → WitL E F s L := by
  induction ht with
  | here => intro E F L h; exact h
  | appL q _ ih => intro E F L h; exact (ih h).appL _
  | appR l _ ih => intro E F L h; exact (ih h).appR _
  | @tabs T t r Γ _ ih =>
    intro E F L h
    refine WitL.tabs (ih ?_)
    rw [List.length_cons, List.replicate_succ', List.append_assoc] at h
    exact h
  | tapp U _ ih => intro E F L h; exact (ih h).tappH _

/-! ## `substTyp` -/

theorem Site.tsub {E1 : Env} {F1 : Flags} {s : Term} {b : Bool} {k : Nat} {E1' : Env}
    {F1' : Flags} {n : Nat} (h : Site E1 F1 s b k E1' F1' n) :
    ∀ {j : Nat} {P : Typ} {E2 : Env} {F2 : Flags}, TSub j P E1 F1 E2 F2 →
      ∃ E2' F2' j' P', Site E2 F2 (substTyp s j P) b k E2' F2' n ∧ TSub j' P' E1' F1' E2' F2' := by
  induction h with
  | app k u => intro j P E2 F2 ht; exact ⟨_, _, _, _, Site.app k _, ht⟩
  | tapp k U => intro j P E2 F2 ht; exact ⟨_, _, _, _, Site.tapp k _, ht⟩
  | @abs E F T t b k E1 F1 n _ ih =>
    intro j P E2 F2 ht
    obtain ⟨E2', F2', j', P', h1, h2⟩ := ih (TSub.var T ht)
    exact ⟨E2', F2', j', P', by rw [substTyp_abs]; exact Site.abs h1, h2⟩
  | appL t2 _ ih =>
    intro j P E2 F2 ht
    obtain ⟨E2', F2', j', P', h1, h2⟩ := ih ht
    exact ⟨E2', F2', j', P', by rw [substTyp_app]; exact Site.appL _ h1, h2⟩
  | appR t1 _ ih =>
    intro j P E2 F2 ht
    obtain ⟨E2', F2', j', P', h1, h2⟩ := ih ht
    exact ⟨E2', F2', j', P', by rw [substTyp_app]; exact Site.appR _ h1, h2⟩
  | @tabs E F T t b k E1 F1 n _ ih =>
    intro j P E2 F2 ht
    obtain ⟨E2', F2', j', P', h1, h2⟩ := ih (TSub.bound T none ht)
    exact ⟨E2', F2', j', P', by rw [substTyp_tabs]; exact Site.tabs h1, h2⟩
  | tappH U _ ih =>
    intro j P E2 F2 ht
    obtain ⟨E2', F2', j', P', h1, h2⟩ := ih ht
    exact ⟨E2', F2', j', P', by rw [substTyp_tapp]; exact Site.tappH _ h1, h2⟩

theorem WitL.tsub {E1 : Env} {F1 : Flags} {s : Term} {L : Nat} (h : WitL E1 F1 s L)
    {j : Nat} {P : Typ} {E2 : Env} {F2 : Flags} (ht : TSub j P E1 F1 E2 F2) :
    WitL E2 F2 (substTyp s j P) L := by
  obtain ⟨b, k, E1', F1', n, C, hs, hk, hv, hr⟩ := h
  obtain ⟨E2', F2', j', P', h1, h2⟩ := hs.tsub ht
  exact ⟨b, k, E2', F2', n, tsubst C j' P', h1, hk, by rw [h2.getVar, hv]; rfl, h2.robust hr⟩

/-! ## `subst` of a term binder the witness does not use -/

theorem VIns.tren_symm {x : Nat} {E E' : Env} (h : VIns x E E') (F : Flags) :
    TRen E' F E F id id where
  tvar _ := rfl
  head _ := rfl
  top := rfl
  bound n := by simp [h.getBound]
  flag _ := rfl

theorem Site.vdel {E' : Env} {F : Flags} {s : Term} {b : Bool} {k : Nat} {E1' : Env}
    {F1 : Flags} {n : Nat} (h : Site E' F s b k E1' F1 n) :
    ∀ {x : Nat} {E : Env} (A : Term), VIns x E E' → k < x + n →
      ∃ E1, Site E F (Sb_shift_var_all.subst s x A) b k E1 F1 n ∧ VIns (x + n) E1 E1' := by
  induction h with
  | app k u =>
    intro x E A hv hk
    refine ⟨E, ?_, hv⟩
    rw [sbSubst_app, sbSubst_var, ite_eq_left_of_eq_true _ _ (by simp; omega)]
    exact Site.app k _
  | tapp k U =>
    intro x E A hv hk
    refine ⟨E, ?_, hv⟩
    rw [sbSubst_tapp, sbSubst_var, ite_eq_left_of_eq_true _ _ (by simp; omega)]
    exact Site.tapp k _
  | @abs E0 F T t b k E1 F1 n _ ih =>
    intro x E A hv hk
    obtain ⟨E2, h1, h2⟩ := ih (Sb_shift_var_all.shift 0 A) (VIns.var T hv) (by omega)
    exact ⟨E2, by rw [sbSubst_abs]; exact Site.abs h1, by rw [show x + (n + 1) = x + 1 + n by omega]; exact h2⟩
  | appL t2 _ ih =>
    intro x E A hv hk
    obtain ⟨E2, h1, h2⟩ := ih A hv hk
    exact ⟨E2, by rw [sbSubst_app]; exact Site.appL _ h1, h2⟩
  | appR t1 _ ih =>
    intro x E A hv hk
    obtain ⟨E2, h1, h2⟩ := ih A hv hk
    exact ⟨E2, by rw [sbSubst_app]; exact Site.appR _ h1, h2⟩
  | @tabs E0 F T t b k E1 F1 n _ ih =>
    intro x E A hv hk
    obtain ⟨E2, h1, h2⟩ := ih (shiftTyp 0 A) (VIns.bound T hv) hk
    exact ⟨E2, by rw [sbSubst_tabs]; exact Site.tabs h1, h2⟩
  | tappH U _ ih =>
    intro x E A hv hk
    obtain ⟨E2, h1, h2⟩ := ih A hv hk
    exact ⟨E2, by rw [sbSubst_tapp]; exact Site.tappH _ h1, h2⟩

/-- A local witness in the body of a redex survives the substitution of the redex variable. -/
theorem WitL.vdel0 {E E' : Env} {F : Flags} {s : Term} (h : WitL E' F s 0) (hv : VIns 0 E E')
    (A : Term) : WitL E F (Sb_shift_var_all.subst s 0 A) 0 := by
  obtain ⟨b, k, E1', F1, n, C, hs, hk, hvar, hr⟩ := h
  obtain ⟨E1, h1, h2⟩ := hs.vdel A hv (by omega)
  exact ⟨b, k, E1, F1, n, C, h1, hk, by rw [← h2.getVar_lt (by omega), hvar],
    by simpa using (h2.tren_symm F1).robust hr⟩

/-! ## A witness makes a term untypeable -/

theorem Site.typed {E : Env} {F : Flags} {s : Term} {b : Bool} {k : Nat} {E' : Env} {F' : Flags}
    {n : Nat} (h : Site E F s b k E' F' n) {T : Typ} (ht : Typed E s T) :
    ∃ C R, getVar E' k = some C ∧ Promote E' C R ∧ headOf R = goodHead b := by
  induction h generalizing T with
  | app k u =>
    cases ht with
    | app h1 hp _ _ =>
      cases h1 with
      | var _ hv => exact ⟨_, _, hv, hp, rfl⟩
  | tapp k U =>
    cases ht with
    | tapp h1 hp _ =>
      cases h1 with
      | var _ hv => exact ⟨_, _, hv, hp, rfl⟩
  | abs _ ih => cases ht with | abs hb => exact ih hb
  | appL t2 _ ih => cases ht with | app h1 _ _ _ => exact ih h1
  | appR t1 _ ih => cases ht with | app _ _ h2 _ => exact ih h2
  | tabs _ ih => cases ht with | tabs hb => exact ih hb
  | tappH U _ ih => cases ht with | tapp h1 _ _ => exact ih h1

theorem Site.flags_none {E : Env} {F : Flags} {s : Term} {b : Bool} {k : Nat} {E' : Env}
    {F' : Flags} {n : Nat} (h : Site E F s b k E' F' n) (hF : ∀ o ∈ F, o = none) :
    ∀ o ∈ F', o = none := by
  induction h with
  | app => exact hF
  | tapp => exact hF
  | abs _ ih => exact ih hF
  | appL _ _ ih => exact ih hF
  | appR _ _ ih => exact ih hF
  | tabs _ ih =>
    refine ih ?_
    intro o ho
    simp only [List.mem_cons] at ho
    rcases ho with ho | ho
    · exact ho
    · exact hF o ho
  | tappH _ _ ih => exact ih hF

theorem WitL.untyped {E : Env} {F : Flags} {s : Term} {L : Nat} (h : WitL E F s L)
    (hF : ∀ o ∈ F, o = none) (T : Typ) : ¬ Typed E s T := by
  intro ht
  obtain ⟨b, k, E', F', n, C, hs, _, hv, hr⟩ := h
  obtain ⟨C', R, hv', hp, hR⟩ := hs.typed ht
  rw [hv] at hv'; cases hv'
  exact hr.not_promote (hs.flags_none hF) hp hR

end SystemF.Claims.shift_var_all
