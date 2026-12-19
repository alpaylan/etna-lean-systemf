import EtnaLean.SystemF.Claims.tshift_all_no_incr.Pred
/-!
# SystemF/tshift_all_no_incr: `clash` decides `subCheck` up to shifts and substitutions

`Ren t t'`: `t'` is `t` with type variables renamed to type variables (the rigid side of
`clash`). `Inst t t'`: `t'` is `t` with type variables replaced by arbitrary types (the flexible
side). The buggy `tshift` is a `Ren`, every `tsubst` is an `Inst`.

`subCheck_false_of_clash`: if `clash tR s t`, then `subCheck g D s' t' = false` for every fuel,
environment and images `s'` / `t'` of `s` / `t` (`Inst` on the flexible side, `Ren` on the rigid
side, `tR` saying which is which).

`shN n` is the buggy `tshift 0` iterated `n` times (it raises every type variable by `n`, bound or
not, because the buggy `tshift` does not raise the cutoff under `All`).
-/

namespace SystemF.Claims.tshift_all_no_incr
open SystemF Typ Term Env SystemF.Sb_tshift_all_no_incr

/-- `t'` is `t` with its type variables renamed to (other) type variables. -/
inductive Ren : Typ → Typ → Prop
  | top : Ren Top Top
  | tvar (a b : Nat) : Ren (TVar a) (TVar b)
  | arr {a b a' b' : Typ} : Ren a a' → Ren b b' → Ren (Arr a b) (Arr a' b')
  | all {a b a' b' : Typ} : Ren a a' → Ren b b' → Ren (All a b) (All a' b')

/-- `t'` is `t` with its type variables replaced by arbitrary types. -/
inductive Inst : Typ → Typ → Prop
  | top : Inst Top Top
  | tvar (a : Nat) (t : Typ) : Inst (TVar a) t
  | arr {a b a' b' : Typ} : Inst a a' → Inst b b' → Inst (Arr a b) (Arr a' b')
  | all {a b a' b' : Typ} : Inst a a' → Inst b b' → Inst (All a b) (All a' b')

theorem Ren.refl : ∀ t : Typ, Ren t t
  | Top => .top
  | TVar a => .tvar a a
  | Arr a b => .arr (Ren.refl a) (Ren.refl b)
  | All a b => .all (Ren.refl a) (Ren.refl b)

theorem Ren.trans {a b c : Typ} (h1 : Ren a b) (h2 : Ren b c) : Ren a c := by
  induction h1 generalizing c with
  | top => exact h2
  | tvar => cases h2; exact .tvar _ _
  | arr _ _ ih1 ih2 => cases h2; exact .arr (ih1 ‹_›) (ih2 ‹_›)
  | all _ _ ih1 ih2 => cases h2; exact .all (ih1 ‹_›) (ih2 ‹_›)

theorem Ren.inst {a b : Typ} (h : Ren a b) : Inst a b := by
  induction h with
  | top => exact .top
  | tvar => exact .tvar _ _
  | arr _ _ ih1 ih2 => exact .arr ih1 ih2
  | all _ _ ih1 ih2 => exact .all ih1 ih2

theorem Inst.trans {a b c : Typ} (h1 : Inst a b) (h2 : Inst b c) : Inst a c := by
  induction h1 generalizing c with
  | top => exact h2
  | tvar => exact .tvar _ _
  | arr _ _ ih1 ih2 => cases h2; exact .arr (ih1 ‹_›) (ih2 ‹_›)
  | all _ _ ih1 ih2 => cases h2; exact .all (ih1 ‹_›) (ih2 ‹_›)

theorem ren_tshift (x : Nat) (t : Typ) : Ren t (tshift x t) := by
  induction t generalizing x with
  | Top => exact .top
  | TVar y => simp only [tshift]; split <;> exact .tvar _ _
  | Arr a b iha ihb => exact .arr (iha x) (ihb x)
  | All a b iha ihb => exact .all (iha x) (ihb x)

theorem inst_tsubst (t : Typ) (x : Nat) (u : Typ) : Inst t (tsubst t x u) := by
  induction t generalizing x u with
  | Top => exact .top
  | TVar y => exact .tvar _ _
  | Arr a b iha ihb => exact .arr (iha x u) (ihb x u)
  | All a b iha ihb => exact .all (iha x u) (ihb (1 + x) (tshift 0 u))

/-! ## The iterated buggy shift -/

/-- The buggy `tshift 0`, `n` times. -/
def shN : Nat → Typ → Typ
  | 0, t => t
  | n + 1, t => tshift 0 (shN n t)

theorem shN_succ' (n : Nat) (t : Typ) : shN (n + 1) t = shN n (tshift 0 t) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [shN] at ih ⊢; rw [ih]

theorem shN_tvar (n y : Nat) : shN n (TVar y) = TVar (y + n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [shN, ih, tshift]; simp; omega

theorem shN_top (n : Nat) : shN n Top = Top := by
  induction n with
  | zero => rfl
  | succ n ih => simp [shN, ih, tshift]

theorem shN_all (n : Nat) (a b : Typ) : shN n (All a b) = All (shN n a) (shN n b) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [shN, ih, tshift]

theorem shN_arr (n : Nat) (a b : Typ) : shN n (Arr a b) = Arr (shN n a) (shN n b) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [shN, ih, tshift]

theorem ren_shN (n : Nat) (t : Typ) : Ren t (shN n t) := by
  induction n with
  | zero => exact Ren.refl t
  | succ n ih => exact ih.trans (ren_tshift 0 _)

theorem shN_eq_tvar {n y : Nat} {t : Typ} (h : shN n t = TVar y) :
    ∃ y0, t = TVar y0 ∧ y = y0 + n := by
  cases t with
  | Top => simp [shN_top] at h
  | TVar y0 => simp [shN_tvar] at h; exact ⟨y0, rfl, h.symm⟩
  | Arr a b => simp [shN_arr] at h
  | All a b => simp [shN_all] at h

theorem shN_ne_top {n : Nat} {t : Typ} (h : t ≠ Top) : shN n t ≠ Top := by
  cases t with
  | Top => exact absurd rfl h
  | TVar y0 => simp [shN_tvar]
  | Arr a b => simp [shN_arr]
  | All a b => simp [shN_all]

/-! ## `clash` and `subCheck` -/

/-- The images `s'` / `t'` of the two sides of `clash tR s t`: the side named by `tR` (`t` if
`tR`, `s` otherwise) is rigid (`Ren`), the other one flexible (`Inst`). -/
def Sides (tR : Bool) (s s' t t' : Typ) : Prop :=
  if tR then Inst s s' ∧ Ren t t' else Ren s s' ∧ Inst t t'

theorem clash_top_right (tR : Bool) (s : Typ) : clash tR s Top = false := by
  cases s <;> simp [clash]

theorem subCheck_false_of_clash (g : Nat) : ∀ (tR : Bool) (s t s' t' : Typ) (D : Env),
    clash tR s t = true → Sides tR s s' t t' → subCheck g D s' t' = false := by
  induction g with
  | zero => intros; simp [subCheck]
  | succ g ih =>
    intro tR s t s' t' D hc hs
    cases tR <;> simp only [Sides, Bool.false_eq_true, ↓reduceIte] at hs <;>
      obtain ⟨h1, h2⟩ := hs <;>
      cases s <;> cases t <;> simp [clash] at hc <;> cases h1 <;> cases h2 <;>
      simp [subCheck]
    all_goals
      intro h
      rcases hc with hc | hc
      · have := ih _ _ _ _ _ D hc (by simp only [Sides]; constructor <;> assumption)
        simp [this] at h
      · exact ih _ _ _ _ _ _ hc (by simp only [Sides]; constructor <;> assumption)

/-! ## Resolving a spine type variable through its bound -/

/-- The subtyping environment `D` holds the spine's bounds `bs` (innermost first) below `m`
further type binders: the bound of type variable `i + m` is a renaming of `bs[i]`. -/
def BndInvAt (m : Nat) (bs : List Typ) (D : Env) : Prop :=
  ∀ i b, getBound D (i + m) = some b → ∃ c, bs[i]? = some c ∧ Ren c b

theorem getBound_ebound_zero (D : Env) (c : Typ) : getBound (EBound D c) 0 = some (tshift 0 c) := by
  simp [getBound]

theorem getBound_ebound_succ (D : Env) (c : Typ) (i : Nat) :
    getBound (EBound D c) (i + 1) = (getBound D i).map (tshift 0) := by
  simp only [getBound, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  cases getBound D i <;> rfl

theorem BndInvAt.ebound {m : Nat} {bs : List Typ} {D : Env} (h : BndInvAt m bs D) (c : Typ) :
    BndInvAt (m + 1) bs (EBound D c) := by
  intro i b hb
  rw [← Nat.add_assoc, getBound_ebound_succ] at hb
  cases hgb : getBound D (i + m) with
  | none => simp [hgb] at hb
  | some b0 =>
    simp only [hgb, Option.map_some, Option.some.injEq] at hb
    obtain ⟨c0, h1, h2⟩ := h i b0 hgb
    exact ⟨c0, h1, hb ▸ h2.trans (ren_tshift 0 _)⟩

theorem BndInvAt.cons {bs : List Typ} {D : Env} (h : BndInvAt 0 bs D) (c : Typ) :
    BndInvAt 0 (c :: bs) (EBound D c) := by
  intro i b hb
  cases i with
  | zero =>
    simp only [Nat.add_zero, getBound_ebound_zero, Option.some.injEq] at hb
    exact ⟨c, rfl, hb ▸ ren_tshift 0 c⟩
  | succ i =>
    simp only [Nat.add_zero, getBound_ebound_succ] at hb
    cases hgb : getBound D i with
    | none => simp [hgb] at hb
    | some b0 =>
      simp only [hgb, Option.map_some, Option.some.injEq] at hb
      obtain ⟨c0, h1, h2⟩ := h i b0 (by simpa using hgb)
      exact ⟨c0, by simpa using h1, hb ▸ h2.trans (ren_tshift 0 _)⟩

/-- `subCheck`'s type-variable rule, away from `Top` and the reflexive case. -/
theorem subCheck_tvar {g x : Nat} {D : Env} {t : Typ} (htop : t ≠ Top) (hne : TVar x ≠ t) :
    subCheck (g + 1) D (TVar x) t =
      match getBound D x with
      | some b => subCheck g D b t
      | none => false := by
  cases t with
  | Top => exact absurd rfl htop
  | TVar y => simp only [subCheck, hne, ↓reduceIte]; cases getBound D x <;> rfl
  | Arr a b => simp only [subCheck, reduceCtorEq, ↓reduceIte]; cases getBound D x <;> rfl
  | All a b => simp only [subCheck, reduceCtorEq, ↓reduceIte]; cases getBound D x <;> rfl

theorem decidingType_some {bs : List Typ} {under : Nat} {τ d e : Typ}
    (h : decidingType bs under τ d = some e) :
    ((∀ n, d ≠ TVar n) ∧ e = d) ∨
      ∃ n, d = TVar (n + under) ∧ τ ≠ TVar n ∧ bs[n]? = some e := by
  cases d with
  | TVar k =>
    right
    simp only [decidingType] at h
    by_cases hk : under ≤ k
    · by_cases hτ : τ = TVar (k - under)
      · simp [hk, hτ] at h
      · simp only [hk, hτ, ↓reduceIte] at h
        exact ⟨k - under, by congr 1; omega, hτ, h⟩
    · simp [hk] at h
  | Top => left; simp [decidingType] at h; exact ⟨by simp, h.symm⟩
  | Arr a b => left; simp [decidingType] at h; exact ⟨by simp, h.symm⟩
  | All a b => left; simp [decidingType] at h; exact ⟨by simp, h.symm⟩

/-- The final comparison: `L` (the reduct's side) against the input's `shN m τ`, where `L` is
an image of the deciding type `e`, or a spine type variable whose spine bound is `e`. -/
theorem finish {m : Nat} {bs : List Typ} {D : Env} {τ e L : Typ} (hinv : BndInvAt m bs D)
    (hcl : clash true e τ = true)
    (hL : Inst e L ∨ ∃ n, L = TVar (n + m) ∧ τ ≠ TVar n ∧ bs[n]? = some e) :
    ∀ g, subCheck g D L (shN m τ) = false := by
  intro g
  rcases hL with hL | ⟨n, rfl, hτ, hbs⟩
  · exact subCheck_false_of_clash g true e τ L _ D hcl ⟨hL, ren_shN m τ⟩
  · cases g with
    | zero => simp [subCheck]
    | succ g =>
      have htop : τ ≠ Top := by rintro rfl; simp [clash_top_right] at hcl
      have hne : TVar (n + m) ≠ shN m τ := by
        intro h
        obtain ⟨y0, rfl, hy⟩ := shN_eq_tvar h.symm
        exact hτ (by congr 1; omega)
      rw [subCheck_tvar (shN_ne_top htop) hne]
      cases hgb : getBound D (n + m) with
      | none => rfl
      | some b =>
        obtain ⟨c, hc, hren⟩ := hinv n b hgb
        rw [hbs] at hc
        cases hc
        exact subCheck_false_of_clash g true e τ b _ D hcl ⟨hren.inst, ren_shN m τ⟩

/-- `hL` of `finish`, from `decidingType`: a non-variable deciding type `d` has `L` as an image,
and a deciding type variable `n + under` becomes the variable `n + m`. -/
theorem finish_hyp {bs : List Typ} {under m : Nat} {τ d e L : Typ}
    (hd : decidingType bs under τ d = some e) (hnv : (∀ n, d ≠ TVar n) → Inst d L)
    (hv : ∀ n, d = TVar (n + under) → L = TVar (n + m)) :
    Inst e L ∨ ∃ n, L = TVar (n + m) ∧ τ ≠ TVar n ∧ bs[n]? = some e := by
  rcases decidingType_some hd with ⟨hnvd, rfl⟩ | ⟨n, hn, hτ, hbs⟩
  · exact .inl (hnv hnvd)
  · exact .inr ⟨n, hv n hn, hτ, hbs⟩

end SystemF.Claims.tshift_all_no_incr
