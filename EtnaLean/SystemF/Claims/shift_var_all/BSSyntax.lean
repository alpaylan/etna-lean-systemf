import EtnaLean.SystemF.Lib.Subst
import EtnaLean.SystemF.Claims.shift_var_all.BSEnv
import EtnaLean.SystemF.Claims.shift_var_all.Red
/-!
# SystemF/shift_var_all, BS: syntax of the buggy step

* The buggy `shift` ignores its cutoff and adds one to every variable (`sbShift_*`), so it
  commutes with the type operations. `incN d` is `d` such shifts, `shiftTypN m c` is `m` times
  `shiftTyp c`, and `trm d m c = incN d ∘ shiftTypN m c` is what `subst` makes of a redex argument
  carried under `d` term and `m` type binders of the body (`c`: type binders of the argument above
  the current subterm).
* `subst` commutes with `shiftTyp` and with `substTyp` (`sbSubst_shiftTyp`, `sbSubst_substTyp`).
* `TopPos t x`: `Var x` occurs in `t` under no `λ` (through applications, `Λ` bodies and type
  application heads). `topUse b y` (b's notion) gives `TopPos (sRed b) y`.
* `TopAt s r Γ`: `r` occurs in `s` at such a position, under the `Λ`s with bounds `Γ` (outermost
  first). Substituting for a `TopPos` variable puts the (type-shifted) argument at a `TopAt`
  position (`TopPos.place`).
-/

namespace SystemF.Claims.shift_var_all
open SystemF Typ Term Env SystemF.Impl SystemF.Lib

/-! ## Equations for the buggy `shift` and `subst` -/

theorem sbShift_cutoff (x : Int) (t : Term) :
    Sb_shift_var_all.shift x t = Sb_shift_var_all.shift 0 t := by
  induction t generalizing x <;> simp [Sb_shift_var_all.shift, *]

@[simp] theorem sbShift_var (y : Nat) : Sb_shift_var_all.shift 0 (Var y) = Var (y + 1) := by
  simp [Sb_shift_var_all.shift, Nat.add_comm]

@[simp] theorem sbShift_abs (T : Typ) (t : Term) :
    Sb_shift_var_all.shift 0 (Abs T t) = Abs T (Sb_shift_var_all.shift 0 t) := by
  simp only [Sb_shift_var_all.shift]; rw [sbShift_cutoff]

@[simp] theorem sbShift_app (t1 t2 : Term) :
    Sb_shift_var_all.shift 0 (App t1 t2) =
      App (Sb_shift_var_all.shift 0 t1) (Sb_shift_var_all.shift 0 t2) := rfl

@[simp] theorem sbShift_tabs (T : Typ) (t : Term) :
    Sb_shift_var_all.shift 0 (TAbs T t) = TAbs T (Sb_shift_var_all.shift 0 t) := rfl

@[simp] theorem sbShift_tapp (t : Term) (T : Typ) :
    Sb_shift_var_all.shift 0 (TApp t T) = TApp (Sb_shift_var_all.shift 0 t) T := rfl

theorem sbSubst_var (y x : Nat) (A : Term) :
    Sb_shift_var_all.subst (Var y) x A = if y < x then Var y else if y = x then A else Var (y - 1) :=
  rfl

@[simp] theorem sbSubst_abs (T : Typ) (t : Term) (x : Nat) (A : Term) :
    Sb_shift_var_all.subst (Abs T t) x A =
      Abs T (Sb_shift_var_all.subst t (x + 1) (Sb_shift_var_all.shift 0 A)) := by
  simp only [Sb_shift_var_all.subst, Nat.add_comm]

@[simp] theorem sbSubst_app (t1 t2 : Term) (x : Nat) (A : Term) :
    Sb_shift_var_all.subst (App t1 t2) x A =
      App (Sb_shift_var_all.subst t1 x A) (Sb_shift_var_all.subst t2 x A) := rfl

@[simp] theorem sbSubst_tabs (T : Typ) (t : Term) (x : Nat) (A : Term) :
    Sb_shift_var_all.subst (TAbs T t) x A = TAbs T (Sb_shift_var_all.subst t x (shiftTyp 0 A)) := by
  simp only [Sb_shift_var_all.subst, shiftTyp_eq]

@[simp] theorem sbSubst_tapp (t : Term) (T : Typ) (x : Nat) (A : Term) :
    Sb_shift_var_all.subst (TApp t T) x A = TApp (Sb_shift_var_all.subst t x A) T := rfl

theorem sRed_tbeta' (T : Typ) (t : Term) (U : Typ) :
    sRed (TApp (TAbs T t) U) = substTyp (sRed t) 0 U := by
  rw [sRed_tbeta, substTyp_eq]

/-! ## Commutation lemmas -/

theorem shiftTyp_sbShift (k : Nat) (t : Term) :
    shiftTyp k (Sb_shift_var_all.shift 0 t) = Sb_shift_var_all.shift 0 (shiftTyp k t) := by
  induction t generalizing k <;> simp [*]

theorem sbShift_substTyp (t : Term) (k : Nat) (U : Typ) :
    Sb_shift_var_all.shift 0 (substTyp t k U) = substTyp (Sb_shift_var_all.shift 0 t) k U := by
  induction t generalizing k U <;> simp [*]

theorem shiftTyp_shiftTyp {k j : Nat} (t : Term) (h : k ≤ j) :
    shiftTyp (j + 1) (shiftTyp k t) = shiftTyp k (shiftTyp j t) := by
  induction t generalizing k j with
  | Var y => rfl
  | Abs T t ih => simp [ih h, tshift_tshift T h]
  | App t1 t2 ih1 ih2 => simp [ih1 h, ih2 h]
  | TAbs T t ih => simp [ih (Nat.succ_le_succ h), tshift_tshift T h]
  | TApp t T ih => simp [ih h, tshift_tshift T h]

theorem shiftTyp_substTyp {k j : Nat} (t : Term) (U : Typ) (h : k ≤ j) :
    shiftTyp j (substTyp t k U) = substTyp (shiftTyp (j + 1) t) k (tshift j U) := by
  induction t generalizing k j U with
  | Var y => rfl
  | Abs T t ih => simp [ih U h, tshift_tsubst_ge T U h]
  | App t1 t2 ih1 ih2 => simp [ih1 U h, ih2 U h]
  | TAbs T t ih =>
    simp [ih (tshift 0 U) (Nat.succ_le_succ h), tshift_tsubst_ge T U h,
      tshift_tshift U (Nat.zero_le j)]
  | TApp t T ih => simp [ih U h, tshift_tsubst_ge T U h]

theorem substTyp_shiftTyp_cancel (t : Term) (k : Nat) (U : Typ) :
    substTyp (shiftTyp k t) k U = t := by
  induction t generalizing k U <;> simp [tsubst_tshift_cancel, *]

theorem sbSubst_shiftTyp (B : Term) (k x : Nat) (A : Term) :
    Sb_shift_var_all.subst (shiftTyp k B) x (shiftTyp k A) =
      shiftTyp k (Sb_shift_var_all.subst B x A) := by
  induction B generalizing k x A with
  | Var y =>
    simp only [shiftTyp_var, sbSubst_var]
    split
    · rfl
    · split <;> rfl
  | Abs T t ih => simp [← shiftTyp_sbShift, ih]
  | App t1 t2 ih1 ih2 => simp [ih1, ih2]
  | TAbs T t ih =>
    simp only [shiftTyp_tabs, sbSubst_tabs]
    rw [← shiftTyp_shiftTyp A (Nat.zero_le k), ih]
  | TApp t T ih => simp [ih]

theorem sbSubst_substTyp (B : Term) (k x : Nat) (U : Typ) (A : Term) :
    Sb_shift_var_all.subst (substTyp B k U) x A =
      substTyp (Sb_shift_var_all.subst B x (shiftTyp k A)) k U := by
  induction B generalizing k x U A with
  | Var y =>
    simp only [substTyp_var, sbSubst_var]
    split
    · rfl
    · split
      · rw [substTyp_shiftTyp_cancel]
      · rfl
  | Abs T t ih => simp [ih, shiftTyp_sbShift]
  | App t1 t2 ih1 ih2 => simp [ih1, ih2]
  | TAbs T t ih =>
    simp only [substTyp_tabs, sbSubst_tabs]
    rw [ih, shiftTyp_shiftTyp A (Nat.zero_le k)]
  | TApp t T ih => simp [ih]

/-! ## The transform of a carried argument -/

/-- `shiftTyp c` applied `m` times. -/
def shiftTypN : Nat → Nat → Term → Term
  | 0, _, t => t
  | m + 1, c, t => shiftTyp c (shiftTypN m c t)

/-- The buggy shift applied `d` times. -/
def incN : Nat → Term → Term
  | 0, t => t
  | d + 1, t => Sb_shift_var_all.shift 0 (incN d t)

/-- What `subst` makes of an argument carried under `d` term and `m` type binders, at a subterm
below `c` type binders of the argument. -/
def trm (d m c : Nat) (t : Term) : Term := incN d (shiftTypN m c t)

theorem shiftTypN_succ' (m c : Nat) (t : Term) :
    shiftTypN (m + 1) c t = shiftTypN m c (shiftTyp c t) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [shiftTypN] at ih ⊢; rw [ih]

theorem shiftTyp_incN (k d : Nat) (t : Term) : shiftTyp k (incN d t) = incN d (shiftTyp k t) := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [incN]; rw [shiftTyp_sbShift, ih]

theorem shiftTypN_shiftTyp_zero (m c : Nat) (t : Term) :
    shiftTypN m (c + 1) (shiftTyp 0 t) = shiftTyp 0 (shiftTypN m c t) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [shiftTypN]; rw [ih, shiftTyp_shiftTyp _ (Nat.zero_le c)]

theorem trm_succ_d (d m : Nat) (A : Term) :
    Sb_shift_var_all.shift 0 (trm d m 0 A) = trm (d + 1) m 0 A := rfl

theorem trm_succ_m (d m : Nat) (A : Term) : shiftTyp 0 (trm d m 0 A) = trm d (m + 1) 0 A := by
  simp only [trm, shiftTyp_incN]; rfl

theorem incN_var (d y : Nat) : incN d (Var y) = Var (y + d) := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [incN, ih, sbShift_var]; rfl

theorem incN_abs (d : Nat) (T : Typ) (t : Term) : incN d (Abs T t) = Abs T (incN d t) := by
  induction d with
  | zero => rfl
  | succ d ih => simp [incN, ih]

theorem incN_app (d : Nat) (t1 t2 : Term) : incN d (App t1 t2) = App (incN d t1) (incN d t2) := by
  induction d with
  | zero => rfl
  | succ d ih => simp [incN, ih]

theorem incN_tabs (d : Nat) (T : Typ) (t : Term) : incN d (TAbs T t) = TAbs T (incN d t) := by
  induction d with
  | zero => rfl
  | succ d ih => simp [incN, ih]

theorem incN_tapp (d : Nat) (t : Term) (T : Typ) : incN d (TApp t T) = TApp (incN d t) T := by
  induction d with
  | zero => rfl
  | succ d ih => simp [incN, ih]

theorem incN_substTyp (d : Nat) (t : Term) (k : Nat) (U : Typ) :
    incN d (substTyp t k U) = substTyp (incN d t) k U := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [incN]; rw [ih, sbShift_substTyp]

theorem shiftTypN_var (m c y : Nat) : shiftTypN m c (Var y) = Var y := by
  induction m with
  | zero => rfl
  | succ m ih => simp [shiftTypN, ih]

theorem shiftTypN_abs (m c : Nat) (T : Typ) (t : Term) :
    shiftTypN m c (Abs T t) = Abs (tshiftN m c T) (shiftTypN m c t) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [shiftTypN, ih, tshiftN]

theorem shiftTypN_app (m c : Nat) (t1 t2 : Term) :
    shiftTypN m c (App t1 t2) = App (shiftTypN m c t1) (shiftTypN m c t2) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [shiftTypN, ih]

theorem shiftTypN_tabs (m c : Nat) (T : Typ) (t : Term) :
    shiftTypN m c (TAbs T t) = TAbs (tshiftN m c T) (shiftTypN m (c + 1) t) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [shiftTypN, ih, tshiftN]

theorem shiftTypN_tapp (m c : Nat) (t : Term) (T : Typ) :
    shiftTypN m c (TApp t T) = TApp (shiftTypN m c t) (tshiftN m c T) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [shiftTypN, ih, tshiftN]

theorem shiftTypN_substTyp0 (m c : Nat) (t : Term) (U : Typ) :
    shiftTypN m c (substTyp t 0 U) = substTyp (shiftTypN m (c + 1) t) 0 (tshiftN m c U) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [shiftTypN, tshiftN]; rw [ih, shiftTyp_substTyp _ _ (Nat.zero_le c)]

theorem trm_var (d m c y : Nat) : trm d m c (Var y) = Var (y + d) := by
  simp [trm, shiftTypN_var, incN_var]

theorem trm_abs (d m c : Nat) (T : Typ) (t : Term) :
    trm d m c (Abs T t) = Abs (tshiftN m c T) (trm d m c t) := by
  simp [trm, shiftTypN_abs, incN_abs]

theorem trm_app (d m c : Nat) (t1 t2 : Term) :
    trm d m c (App t1 t2) = App (trm d m c t1) (trm d m c t2) := by
  simp [trm, shiftTypN_app, incN_app]

theorem trm_tabs (d m c : Nat) (T : Typ) (t : Term) :
    trm d m c (TAbs T t) = TAbs (tshiftN m c T) (trm d m (c + 1) t) := by
  simp [trm, shiftTypN_tabs, incN_tabs]

theorem trm_tapp (d m c : Nat) (t : Term) (T : Typ) :
    trm d m c (TApp t T) = TApp (trm d m c t) (tshiftN m c T) := by
  simp [trm, shiftTypN_tapp, incN_tapp]

theorem trm_substTyp0 (d m c : Nat) (t : Term) (U : Typ) :
    trm d m c (substTyp t 0 U) = substTyp (trm d m (c + 1) t) 0 (tshiftN m c U) := by
  simp [trm, shiftTypN_substTyp0, incN_substTyp]

theorem trm_shiftTyp_zero (d m k : Nat) (t : Term) :
    trm d m (k + 1) (shiftTyp 0 t) = shiftTyp 0 (trm d m k t) := by
  simp only [trm, shiftTypN_shiftTyp_zero, shiftTyp_incN]

theorem trm_shiftTypN_zero (d m c n : Nat) (t : Term) :
    trm d m (c + n) (shiftTypN n 0 t) = shiftTypN n 0 (trm d m c t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [shiftTypN]
    rw [← Nat.add_assoc, trm_shiftTyp_zero, ih]

/-! ## Positions under no `λ` -/

inductive TopPos : Term → Nat → Prop where
  | var (x : Nat) : TopPos (Var x) x
  | appL {l : Term} (q : Term) {x : Nat} : TopPos l x → TopPos (App l q) x
  | appR (l : Term) {q : Term} {x : Nat} : TopPos q x → TopPos (App l q) x
  | tabs (T : Typ) {t : Term} {x : Nat} : TopPos t x → TopPos (TAbs T t) x
  | tapp {t : Term} (U : Typ) {x : Nat} : TopPos t x → TopPos (TApp t U) x

inductive TopAt : Term → Term → List Typ → Prop where
  | here (r : Term) : TopAt r r []
  | appL {l r : Term} (q : Term) {Γ : List Typ} : TopAt l r Γ → TopAt (App l q) r Γ
  | appR (l : Term) {q r : Term} {Γ : List Typ} : TopAt q r Γ → TopAt (App l q) r Γ
  | tabs (T : Typ) {t r : Term} {Γ : List Typ} : TopAt t r Γ → TopAt (TAbs T t) r (T :: Γ)
  | tapp {t r : Term} (U : Typ) {Γ : List Typ} : TopAt t r Γ → TopAt (TApp t U) r Γ

theorem TopPos.shiftTyp' {t : Term} {y : Nat} (h : TopPos t y) (k : Nat) : TopPos (shiftTyp k t) y := by
  induction h generalizing k with
  | var => exact TopPos.var _
  | appL q _ ih => exact TopPos.appL _ (ih k)
  | appR l _ ih => exact TopPos.appR _ (ih k)
  | tabs T _ ih => simp only [shiftTyp_tabs]; exact TopPos.tabs _ (ih (k + 1))
  | tapp U _ ih => exact TopPos.tapp _ (ih k)

theorem TopPos.substTyp' {t : Term} {y : Nat} (h : TopPos t y) (k : Nat) (U : Typ) :
    TopPos (substTyp t k U) y := by
  induction h generalizing k U with
  | var => exact TopPos.var _
  | appL q _ ih => exact TopPos.appL _ (ih k U)
  | appR l _ ih => exact TopPos.appR _ (ih k U)
  | tabs T _ ih => simp only [substTyp_tabs]; exact TopPos.tabs _ (ih _ _)
  | tapp U' _ ih => exact TopPos.tapp _ (ih k U)

theorem TopPos.sbSubst {B : Term} {x : Nat} (h : TopPos B x) {A : Term} {y : Nat}
    (hA : TopPos A y) : TopPos (Sb_shift_var_all.subst B x A) y := by
  induction h generalizing A with
  | var => simpa [sbSubst_var] using hA
  | appL q _ ih => exact TopPos.appL _ (ih hA)
  | appR l _ ih => exact TopPos.appR _ (ih hA)
  | tabs T _ ih => rw [sbSubst_tabs]; exact TopPos.tabs _ (ih (hA.shiftTyp' 0))
  | tapp U _ ih => exact TopPos.tapp _ (ih hA)

/-- b's `topUse b y` puts `Var y` at a position under no `λ` of the buggy reduct. -/
theorem topUse_topPos : ∀ (b : Term) (y : Nat), topUse b y = true → TopPos (sRed b) y
  | Var x, y, h => by
    have h' : (x == y) = true := h
    simp only [beq_iff_eq] at h'; subst h'; exact TopPos.var _
  | Abs _ _, _, h => by simp [topUse] at h
  | App (Abs T b2) a2, y, h => by
    have h' : (topUse b2 0 && topUse a2 y) = true := h
    simp only [Bool.and_eq_true] at h'
    rw [sRed_beta]
    exact (topUse_topPos b2 0 h'.1).sbSubst (topUse_topPos a2 y h'.2)
  | App (Var z) t2, y, h => topUse_topPos_app (by simp) (topUse_topPos _ y) (topUse_topPos t2 y) h
  | App (App u v) t2, y, h =>
    topUse_topPos_app (by simp) (topUse_topPos _ y) (topUse_topPos t2 y) h
  | App (TAbs T u) t2, y, h =>
    topUse_topPos_app (by simp) (topUse_topPos _ y) (topUse_topPos t2 y) h
  | App (TApp u T) t2, y, h =>
    topUse_topPos_app (by simp) (topUse_topPos _ y) (topUse_topPos t2 y) h
  | TAbs T t, y, h => by rw [sRed_tabs]; exact TopPos.tabs _ (topUse_topPos t y h)
  | TApp (TAbs T t) U, y, h => by
    rw [sRed_tbeta']; exact (topUse_topPos t y h).substTyp' 0 U
  | TApp (Var z) U, y, h => by rw [sRed_tapp (by simp)]; exact TopPos.tapp _ (topUse_topPos _ y h)
  | TApp (Abs T u) U, y, h => by
    rw [sRed_tapp (by simp)]; exact TopPos.tapp _ (topUse_topPos _ y h)
  | TApp (App u v) U, y, h => by
    rw [sRed_tapp (by simp)]; exact TopPos.tapp _ (topUse_topPos _ y h)
  | TApp (TApp u T) U, y, h => by
    rw [sRed_tapp (by simp)]; exact TopPos.tapp _ (topUse_topPos _ y h)
where
  topUse_topPos_app {t1 t2 : Term} {y : Nat} (h1 : ∀ T b, t1 ≠ Abs T b)
      (ih1 : topUse t1 y = true → TopPos (sRed t1) y) (ih2 : topUse t2 y = true → TopPos (sRed t2) y)
      (h : (topUse t1 y || topUse t2 y) = true) : TopPos (sRed (App t1 t2)) y := by
    rw [sRed_app h1]
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact TopPos.appL _ (ih1 h)
    · exact TopPos.appR _ (ih2 h)

/-- Substituting for a variable under no `λ` puts the argument, shifted over the `Λ`s above it, at
a `TopAt` position. -/
theorem TopPos.place {B : Term} {x : Nat} (h : TopPos B x) (A : Term) :
    ∃ Γ : List Typ, TopAt (Sb_shift_var_all.subst B x A) (shiftTypN Γ.length 0 A) Γ := by
  induction h generalizing A with
  | var => exact ⟨[], by simpa [sbSubst_var, shiftTypN] using TopAt.here A⟩
  | appL q _ ih => obtain ⟨Γ, h⟩ := ih A; exact ⟨Γ, TopAt.appL _ h⟩
  | appR l _ ih => obtain ⟨Γ, h⟩ := ih A; exact ⟨Γ, TopAt.appR _ h⟩
  | tabs T _ ih =>
    obtain ⟨Γ, h⟩ := ih (shiftTyp 0 A)
    refine ⟨T :: Γ, ?_⟩
    rw [sbSubst_tabs, List.length_cons, shiftTypN_succ']
    exact TopAt.tabs _ h
  | tapp U _ ih => obtain ⟨Γ, h⟩ := ih A; exact ⟨Γ, TopAt.tapp _ h⟩

theorem TopAt.sbSubst {s r : Term} {Γ : List Typ} (h : TopAt s r Γ) (x : Nat) (A : Term) :
    TopAt (Sb_shift_var_all.subst s x A) (Sb_shift_var_all.subst r x (shiftTypN Γ.length 0 A)) Γ := by
  induction h generalizing A with
  | here => exact TopAt.here _
  | appL q _ ih => exact TopAt.appL _ (ih A)
  | appR l _ ih => exact TopAt.appR _ (ih A)
  | tabs T _ ih =>
    rw [sbSubst_tabs, List.length_cons, shiftTypN_succ']
    exact TopAt.tabs _ (ih _)
  | tapp U _ ih => exact TopAt.tapp _ (ih A)

theorem sbSubst_shiftTypN_zero (n : Nat) (B : Term) (x : Nat) (A : Term) :
    Sb_shift_var_all.subst (shiftTypN n 0 B) x (shiftTypN n 0 A) =
      shiftTypN n 0 (Sb_shift_var_all.subst B x A) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [shiftTypN]; rw [sbSubst_shiftTyp, ih]

theorem TopAt.trm' {s r : Term} {Γ : List Typ} (h : TopAt s r Γ) (d m c : Nat) :
    ∃ Γ' : List Typ, Γ'.length = Γ.length ∧ TopAt (trm d m c s) (trm d m (c + Γ.length) r) Γ' := by
  induction h generalizing c with
  | here => exact ⟨[], rfl, TopAt.here _⟩
  | appL q _ ih =>
    obtain ⟨Γ', h1, h2⟩ := ih c; exact ⟨Γ', h1, by rw [trm_app]; exact TopAt.appL _ h2⟩
  | appR l _ ih =>
    obtain ⟨Γ', h1, h2⟩ := ih c; exact ⟨Γ', h1, by rw [trm_app]; exact TopAt.appR _ h2⟩
  | @tabs T t r Γ _ ih =>
    obtain ⟨Γ', h1, h2⟩ := ih (c + 1)
    refine ⟨tshiftN m c T :: Γ', by simp [h1], ?_⟩
    rw [trm_tabs, List.length_cons, show c + (Γ.length + 1) = c + 1 + Γ.length by omega]
    exact TopAt.tabs _ h2
  | tapp U _ ih =>
    obtain ⟨Γ', h1, h2⟩ := ih c; exact ⟨Γ', h1, by rw [trm_tapp]; exact TopAt.tapp _ h2⟩

end SystemF.Claims.shift_var_all
