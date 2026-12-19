import EtnaLean.SystemF.Claims.shift_var_all.BSRobust
/-!
# SystemF/shift_var_all, BS: how the step changes environments

Well-formedness-free versions of the library's `InsV` / `InsB` / `SubstB`, with the flags of the
type binders:

* `VIns x E E'`: `E'` is `E` with a term binder inserted at term depth `x` (the redex binder that
  `subst` removes);
* `BIns o k E F E' F'`: a type binder (flag `o`) inserted at type depth `k` (`shiftTyp k`);
* `TSub k P E1 F1 E2 F2`: the type binder at depth `k` instantiated by `P` (`substTyp · k P`), `P`
  a `HeadSub` of its bound, flagged `some true` only if `P = Top`;
* `JEnv m e F E G`: `E` is `e` with `m` type binders and some term binders on top;
* `AEnv m c es fs Fs Gs`: `Fs` is `es` with `m` type binders inserted at type depth `c` (and term
  binders, which do not matter for types): the environment of a redex argument once `subst` has
  carried it under the binders of the body.
-/

namespace SystemF.Claims.shift_var_all
open SystemF Typ Term Env SystemF.Impl SystemF.Lib

/-! ## Inserting a term binder -/

inductive VIns : Nat → Env → Env → Prop where
  | here {E : Env} {U : Typ} : VIns 0 E (EVar E U)
  | var {x : Nat} {E E' : Env} (T : Typ) : VIns x E E' → VIns (x + 1) (EVar E T) (EVar E' T)
  | bound {x : Nat} {E E' : Env} (T : Typ) : VIns x E E' → VIns x (EBound E T) (EBound E' T)

theorem VIns.getBound {x : Nat} {E E' : Env} (h : VIns x E E') (n : Nat) :
    getBound E' n = getBound E n := by
  induction h generalizing n with
  | here => rfl
  | var _ _ ih => simp [ih]
  | bound _ _ ih =>
    cases n with
    | zero => rfl
    | succ n => simp [ih]

theorem VIns.getVar_lt {x : Nat} {E E' : Env} (h : VIns x E E') {i : Nat} (hi : i < x) :
    getVar E' i = getVar E i := by
  induction h generalizing i with
  | here => omega
  | var _ _ ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [getVar_evar_succ]; exact ih (by omega)
  | bound _ _ ih => simp only [getVar_ebound, ih hi]

theorem VIns.tren {x : Nat} {E E' : Env} (h : VIns x E E') (F : Flags) : TRen E F E' F id id where
  tvar _ := rfl
  head _ := rfl
  top := rfl
  bound n := by simp [h.getBound]
  flag _ := rfl

/-! ## Inserting a type binder -/

inductive BIns (o : Option Bool) : Nat → Env → Flags → Env → Flags → Prop where
  | here {E : Env} {F : Flags} {U : Typ} : BIns o 0 E F (EBound E U) (o :: F)
  | var {k : Nat} {E E' : Env} {F F' : Flags} (T : Typ) :
      BIns o k E F E' F' → BIns o k (EVar E T) F (EVar E' (tshift k T)) F'
  | bound {k : Nat} {E E' : Env} {F F' : Flags} (T : Typ) (o' : Option Bool) :
      BIns o k E F E' F' → BIns o (k + 1) (EBound E T) (o' :: F) (EBound E' (tshift k T)) (o' :: F')

/-- The index map of inserting a type binder at depth `k`. -/
def insIdx (k n : Nat) : Nat := if k ≤ n then n + 1 else n

theorem insIdx_succ (k n : Nat) : insIdx (k + 1) (n + 1) = insIdx k n + 1 := by
  simp only [insIdx]; split <;> split <;> omega

theorem tshift_zero_tshift (k : Nat) (T : Typ) :
    tshift 0 (tshift k T) = tshift (k + 1) (tshift 0 T) :=
  (tshift_tshift T (Nat.zero_le k)).symm

theorem BIns.getVar {o : Option Bool} {k : Nat} {E E' : Env} {F F' : Flags}
    (h : BIns o k E F E' F') (i : Nat) : getVar E' i = (getVar E i).map (tshift k) := by
  induction h generalizing i with
  | here => simp
  | var _ _ ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i
  | bound _ _ _ ih =>
    simp only [getVar_ebound, ih, Option.map_map]
    congr 1; funext U; simp [Function.comp, tshift_zero_tshift]

theorem BIns.getBound {o : Option Bool} {k : Nat} {E E' : Env} {F F' : Flags}
    (h : BIns o k E F E' F') (n : Nat) :
    getBound E' (insIdx k n) = (getBound E n).map (tshift k) := by
  induction h generalizing n with
  | here => simp [insIdx]
  | var _ _ ih => simp [ih]
  | bound _ _ _ ih =>
    cases n with
    | zero => simp [insIdx, tshift_zero_tshift]
    | succ n =>
      rw [insIdx_succ, getBound_ebound_succ, ih, getBound_ebound_succ, Option.map_map,
        Option.map_map]
      congr 1; funext U; simp [Function.comp, tshift_zero_tshift]

theorem BIns.flag {o : Option Bool} {k : Nat} {E E' : Env} {F F' : Flags}
    (h : BIns o k E F E' F') (n : Nat) : F'[insIdx k n]? = F[n]? := by
  induction h generalizing n with
  | here => simp [insIdx]
  | var _ _ ih => exact ih n
  | bound _ _ _ ih =>
    cases n with
    | zero => simp [insIdx]
    | succ n => rw [insIdx_succ]; simpa using ih n

theorem BIns.tren {o : Option Bool} {k : Nat} {E E' : Env} {F F' : Flags}
    (h : BIns o k E F E' F') : TRen E F E' F' (insIdx k) (tshift k) where
  tvar n := by simp only [tshift_tvar, insIdx]; split <;> rfl
  head T := TRen.tshift_head k T
  top := rfl
  bound n := h.getBound n
  flag n := h.flag n

/-! ## Instantiating a type binder -/

inductive TSub : Nat → Typ → Env → Flags → Env → Flags → Prop where
  | here {E : Env} {F : Flags} {P Q : Typ} {b0 : Bool} :
      HeadSub E P Q → (b0 = true → P = Top) → TSub 0 P (EBound E Q) (some b0 :: F) E F
  | var {k : Nat} {P : Typ} {E1 E2 : Env} {F1 F2 : Flags} (T : Typ) :
      TSub k P E1 F1 E2 F2 → TSub k P (EVar E1 T) F1 (EVar E2 (tsubst T k P)) F2
  | bound {k : Nat} {P : Typ} {E1 E2 : Env} {F1 F2 : Flags} (T : Typ) (o : Option Bool) :
      TSub k P E1 F1 E2 F2 →
        TSub (k + 1) (tshift 0 P) (EBound E1 T) (o :: F1) (EBound E2 (tsubst T k P)) (o :: F2)

/-- The index map of removing the type binder at depth `k` (for `n ≠ k`). -/
def delIdx (k n : Nat) : Nat := if n < k then n else n - 1

theorem tsubst_tvar_self (k : Nat) (P : Typ) : tsubst (TVar k) k P = P := by
  simp [tsubst_tvar]

theorem tsubst_tvar_ne {n k : Nat} (P : Typ) (h : n ≠ k) :
    tsubst (TVar n) k P = TVar (delIdx k n) := by
  rw [tsubst_tvar]; simp only [delIdx]
  by_cases h1 : n < k <;> simp [h1, h]

theorem TSub.getVar {k : Nat} {P : Typ} {E1 E2 : Env} {F1 F2 : Flags}
    (h : TSub k P E1 F1 E2 F2) (i : Nat) :
    getVar E2 i = (getVar E1 i).map (fun U => tsubst U k P) := by
  induction h generalizing i with
  | here =>
    simp only [getVar_ebound, Option.map_map]
    rw [show ((fun U => tsubst U 0 _) ∘ tshift 0) = id from funext fun U => tsubst_tshift_cancel U 0 _]
    simp
  | var T _ ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i
  | bound T _ _ ih =>
    simp only [getVar_ebound, ih i, Option.map_map]
    congr 1; funext U; simp only [Function.comp, tsubst_tshift_zero]

theorem TSub.getBound_ne {k : Nat} {P : Typ} {E1 E2 : Env} {F1 F2 : Flags}
    (h : TSub k P E1 F1 E2 F2) {n : Nat} (hn : n ≠ k) :
    getBound E2 (delIdx k n) = (getBound E1 n).map (fun U => tsubst U k P) := by
  induction h generalizing n with
  | here =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [delIdx, show ¬ n + 1 < 0 by omega, ite_false, Nat.add_sub_cancel,
      getBound_ebound_succ, Option.map_map]
    rw [show ((fun U => tsubst U 0 _) ∘ tshift 0) = id from funext fun U => tsubst_tshift_cancel U 0 _]
    simp
  | var T _ ih => simpa using ih hn
  | @bound k P E1 E2 F1 F2 T o _ ih =>
    cases n with
    | zero =>
      simp [delIdx, tsubst_tshift_zero]
    | succ n =>
      have hd : delIdx (k + 1) (n + 1) = delIdx k n + 1 := by
        simp only [delIdx]; split <;> split <;> omega
      rw [hd, getBound_ebound_succ, ih (by omega), getBound_ebound_succ, Option.map_map,
        Option.map_map]
      congr 1; funext U; simp only [Function.comp, tsubst_tshift_zero]

theorem TSub.getBound_eq {k : Nat} {P : Typ} {E1 E2 : Env} {F1 F2 : Flags}
    (h : TSub k P E1 F1 E2 F2) : ∃ Q', getBound E1 k = some Q' ∧ HeadSub E2 P (tsubst Q' k P) := by
  induction h with
  | @here E F P Q b0 hs _ => exact ⟨tshift 0 Q, rfl, by rw [tsubst_tshift_cancel]; exact hs⟩
  | @var k P E1 E2 F1 F2 T _ ih =>
    obtain ⟨Q', h1, hs⟩ := ih
    have := (TRen.evar E2 ([] : Flags) (tsubst T k P)).headSub hs
    exact ⟨Q', by simpa using h1, by simpa using this⟩
  | @bound k P E1 E2 F1 F2 T o _ ih =>
    obtain ⟨Q', h1, hs⟩ := ih
    refine ⟨tshift 0 Q', by simp only [getBound_ebound_succ, h1, Option.map_some], ?_⟩
    rw [tsubst_tshift_zero]
    exact (TRen.ebound _ ([] : Flags) (tsubst T k P) o).headSub hs

theorem TSub.flag_ne {k : Nat} {P : Typ} {E1 E2 : Env} {F1 F2 : Flags}
    (h : TSub k P E1 F1 E2 F2) {n : Nat} (hn : n ≠ k) : F2[delIdx k n]? = F1[n]? := by
  induction h generalizing n with
  | here =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp [delIdx]
  | var T _ ih => exact ih hn
  | @bound k P E1 E2 F1 F2 T o _ ih =>
    cases n with
    | zero => simp [delIdx]
    | succ n =>
      have hd : delIdx (k + 1) (n + 1) = delIdx k n + 1 := by
        simp only [delIdx]; split <;> split <;> omega
      rw [hd]; simpa using ih (by omega)

theorem TSub.flag_eq {k : Nat} {P : Typ} {E1 E2 : Env} {F1 F2 : Flags}
    (h : TSub k P E1 F1 E2 F2) : ∃ b0, F1[k]? = some (some b0) ∧ (b0 = true → P = Top) := by
  induction h with
  | @here E F P Q b0 _ hb => exact ⟨b0, rfl, hb⟩
  | var T _ ih => exact ih
  | bound T o _ ih =>
    obtain ⟨b0, h1, h2⟩ := ih
    exact ⟨b0, by simpa using h1, fun hb => by rw [h2 hb]; rfl⟩

theorem tsubst_head_of_ne_one {C : Typ} (k : Nat) (P : Typ) (h : headOf C ≠ 1) :
    headOf (tsubst C k P) = headOf C := by
  cases C <;> simp_all [headOf]

theorem TSub.chain {k : Nat} {P : Typ} {E1 E2 : Env} {F1 F2 : Flags}
    (h : TSub k P E1 F1 E2 F2) {C R : Typ} (hc : Chain E1 C R) (hR : 2 ≤ headOf R) :
    ∃ R', Chain E2 (tsubst C k P) R' ∧ headOf R' = headOf R := by
  induction hc with
  | stop hne =>
    refine ⟨tsubst _ k P, Chain.stop ?_, tsubst_head_of_ne_one k P hne⟩
    rw [tsubst_head_of_ne_one k P hne]; exact hne
  | @step n U R hb _ ih =>
    obtain ⟨R', h1, h2⟩ := ih hR
    by_cases hn : n = k
    · subst hn
      obtain ⟨Q', hQ, hs⟩ := h.getBound_eq
      rw [hb] at hQ; cases hQ
      rw [tsubst_tvar_self]
      obtain ⟨R'', h3, h4⟩ := hs R' h1 (by rw [h2]; exact hR)
      exact ⟨R'', h3, by rw [h4, h2]⟩
    · rw [tsubst_tvar_ne P hn]
      exact ⟨R', Chain.step (by rw [h.getBound_ne hn, hb]; rfl) h1, h2⟩

theorem TSub.topChain {k : Nat} {P : Typ} {E1 E2 : Env} {F1 F2 : Flags}
    (h : TSub k P E1 F1 E2 F2) {C : Typ} (hc : TopChain E1 F1 C) :
    TopChain E2 F2 (tsubst C k P) := by
  obtain ⟨b0, hk, hb0⟩ := h.flag_eq
  induction hc with
  | top => exact TopChain.top
  | @keep n U hf hb _ ih =>
    have hn : n ≠ k := by rintro rfl; rw [hk] at hf; cases hf
    rw [tsubst_tvar_ne P hn]
    exact TopChain.keep (by rw [h.flag_ne hn, hf]) (by rw [h.getBound_ne hn, hb]; rfl) ih
  | @inst n hf =>
    by_cases hn : n = k
    · subst hn
      rw [hk] at hf; cases hf
      rw [tsubst_tvar_self, hb0 rfl]
      exact TopChain.top
    · rw [tsubst_tvar_ne P hn]
      exact TopChain.inst (by rw [h.flag_ne hn, hf])

theorem TSub.robust {k : Nat} {P : Typ} {E1 E2 : Env} {F1 F2 : Flags}
    (h : TSub k P E1 F1 E2 F2) {b : Bool} {C : Typ} (hr : Robust b E1 F1 C) :
    Robust b E2 F2 (tsubst C k P) := by
  rcases hr with ⟨R, h1, h2⟩ | h1
  · obtain ⟨R', h3, h4⟩ := h.chain h1 (by rw [h2]; cases b <;> decide)
    exact Or.inl ⟨R', h3, by rw [h4, h2]⟩
  · exact Or.inr (h.topChain h1)

/-! ## Binders inserted below: the environment of a substituted argument -/

inductive JEnv (e : Env) (F : Flags) : Nat → Env → Flags → Prop where
  | refl : JEnv e F 0 e F
  | var {m : Nat} {E : Env} {G : Flags} (T : Typ) : JEnv e F m E G → JEnv e F m (EVar E T) G
  | bound {m : Nat} {E : Env} {G : Flags} (T : Typ) (o : Option Bool) :
      JEnv e F m E G → JEnv e F (m + 1) (EBound E T) (o :: G)

/-- `tshift c` applied `m` times. -/
def tshiftN : Nat → Nat → Typ → Typ
  | 0, _, T => T
  | m + 1, c, T => tshift c (tshiftN m c T)

theorem tshiftN_succ (m c : Nat) (T : Typ) : tshiftN (m + 1) c T = tshift c (tshiftN m c T) := rfl

theorem tshiftN_tvar (m c n : Nat) :
    tshiftN m c (TVar n) = TVar (if n < c then n else n + m) := by
  induction m with
  | zero => simp [tshiftN]
  | succ m ih =>
    rw [tshiftN_succ, ih, tshift_tvar]
    split <;> split <;> first | rfl | (congr 1; omega) | omega

theorem tshiftN_head (m c : Nat) (T : Typ) : headOf (tshiftN m c T) = headOf T := by
  induction m with
  | zero => rfl
  | succ m ih => rw [tshiftN_succ, TRen.tshift_head, ih]

theorem tshiftN_top (m c : Nat) : tshiftN m c Top = Top := by
  induction m with
  | zero => rfl
  | succ m ih => rw [tshiftN_succ, ih]; rfl

theorem tshiftN_tshift_zero (m c : Nat) (T : Typ) :
    tshiftN m (c + 1) (tshift 0 T) = tshift 0 (tshiftN m c T) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [tshiftN_succ, ih, tshiftN_succ, tshift_zero_tshift]

theorem JEnv.getBound {e : Env} {F : Flags} {m : Nat} {E : Env} {G : Flags} (h : JEnv e F m E G)
    (n : Nat) : getBound E (n + m) = (getBound e n).map (tshiftN m 0) := by
  induction h with
  | refl => simp [tshiftN]
  | var _ _ ih => simpa using ih
  | @bound m E G T o _ ih =>
    rw [show n + (m + 1) = (n + m) + 1 by omega, getBound_ebound_succ, ih, Option.map_map]
    rfl

theorem JEnv.flag {e : Env} {F : Flags} {m : Nat} {E : Env} {G : Flags} (h : JEnv e F m E G)
    (n : Nat) : G[n + m]? = F[n]? := by
  induction h with
  | refl => rfl
  | var _ _ ih => exact ih
  | @bound m E G T o _ ih => rw [show n + (m + 1) = (n + m) + 1 by omega]; simpa using ih

inductive AEnv (e : Env) (F : Flags) (m : Nat) (E : Env) (G : Flags) :
    Nat → Env → Flags → Env → Flags → Prop where
  | base : JEnv e F m E G → AEnv e F m E G 0 e F E G
  | var {c : Nat} {es Fs : Env} {fs Gs : Flags} (T : Typ) :
      AEnv e F m E G c es fs Fs Gs → AEnv e F m E G c (EVar es T) fs (EVar Fs (tshiftN m c T)) Gs
  | bound {c : Nat} {es Fs : Env} {fs Gs : Flags} (T : Typ) (o : Option Bool) :
      AEnv e F m E G c es fs Fs Gs →
        AEnv e F m E G (c + 1) (EBound es T) (o :: fs) (EBound Fs (tshiftN m c T)) (o :: Gs)

/-- The index map of inserting `m` type binders at depth `c`. -/
def insNIdx (m c n : Nat) : Nat := if n < c then n else n + m

theorem insNIdx_succ (m c n : Nat) : insNIdx m (c + 1) (n + 1) = insNIdx m c n + 1 := by
  simp only [insNIdx]; split <;> split <;> omega

section
variable {e : Env} {F : Flags} {m : Nat} {E : Env} {G : Flags}

theorem AEnv.getBound {c : Nat} {es Fs : Env} {fs Gs : Flags}
    (h : AEnv e F m E G c es fs Fs Gs) (n : Nat) :
    Impl.getBound Fs (insNIdx m c n) = (Impl.getBound es n).map (tshiftN m c) := by
  induction h generalizing n with
  | base hj => simpa [insNIdx] using hj.getBound n
  | var _ _ ih => simpa using ih n
  | bound _ _ _ ih =>
    cases n with
    | zero => simp [insNIdx, tshiftN_tshift_zero]
    | succ n =>
      rw [insNIdx_succ, getBound_ebound_succ, ih, getBound_ebound_succ, Option.map_map,
        Option.map_map]
      congr 1; funext U; simp [Function.comp, tshiftN_tshift_zero]

theorem AEnv.flag {c : Nat} {es Fs : Env} {fs Gs : Flags}
    (h : AEnv e F m E G c es fs Fs Gs) (n : Nat) : Gs[insNIdx m c n]? = fs[n]? := by
  induction h generalizing n with
  | base hj => simpa [insNIdx] using hj.flag n
  | var _ _ ih => exact ih n
  | bound _ _ _ ih =>
    cases n with
    | zero => simp [insNIdx]
    | succ n => rw [insNIdx_succ]; simpa using ih n

theorem AEnv.tren {c : Nat} {es Fs : Env} {fs Gs : Flags} (h : AEnv e F m E G c es fs Fs Gs) :
    TRen es fs Fs Gs (insNIdx m c) (tshiftN m c) where
  tvar n := by rw [tshiftN_tvar]; rfl
  head T := tshiftN_head m c T
  top := tshiftN_top m c
  bound n := h.getBound n
  flag n := h.flag n

end

end SystemF.Claims.shift_var_all
