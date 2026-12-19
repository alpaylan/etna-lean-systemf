import EtnaLean.SystemF.Claims.tsubst_all_no_tshift.Pred
/-!
# SystemF/tsubst_all_no_tshift: bug soundness (`member x → ¬ P x`)

Everything here is about the buggy code `SystemF.Sb_tsubst_all_no_tshift` (its `pstep` and its
type checker) and uses only its definitions; no `Lib` theorem is used.

The argument (the blind author's, made precise):

* **Mismatch** `Mis p S T`: along one path of `Arr`/`All` constructors shared by `S` and `T`,
  arriving at polarity `+`, `S` has `TVar i` where `T` has `TVar j` with `j < i`. Then `S <: T`
  (`p = true`) or `T <: S` (`p = false`) is false at every fuel and in every environment
  (`Mis.subCheck_false`): `subCheck` is a conjunction over `Arr`/`All`, and `TVar i <: TVar j`
  fails because `getBound e y` only reaches variables `> y` (`subCheck_tvar_false`).
* **The redex** `TApp (TAbs B body) A`. The input's type is `tsubst Tb 0 A` (`Tb` the body's
  type), which puts `A` *unshifted* under every `All` of `Tb`, i.e. under every `TAbs` of the
  body. The reduct `substTyp body' 0 A` puts `↑ⁿᵗ A` (`shiftN 0 nt A`) at an annotation met after
  `nt` type abstractions. The environments of the two body walks are related by `Inv`.
* **Annotations** (`annHit`, `mis_ann`): `tsubst ann nt (↑ⁿᵗ A)` against `tsubst ann nt A`.
* **The head's result type** (`resultHit`, `mis_result`): the input reads `tsubst (↑ˢ ty) nt A`,
  the reduct `↑ˢ (tsubst ty xs (↑ˣˢ A))`, with `nt = xs + s` (`s` the shifts of `getVar` /
  `getBound` between the binder and the head).
* **The copies of `A`** (`mis_copy`): at a free variable of `A` of the right polarity the reduct's
  index is strictly larger.
* **The spine** (`outer_mis`): `Abs` / `TAbs` wrappers add the same binder on both sides.
-/

namespace SystemF.Claims.tsubst_all_no_tshift.BS
open SystemF Typ Term Env SystemF.Sb_tsubst_all_no_tshift SystemF.SpecLibSb_tsubst_all_no_tshift

/-! ## Free type variables bounded from below -/

/-- Every type variable of `T` that is free at binder depth `d` is `≥ m` once the `d` binders are
removed (`y < d` is bound, else `y - d ≥ m`). -/
def fvGe (m d : Nat) : Typ → Bool
  | Top => true
  | TVar y => decide (y < d) || decide (m + d ≤ y)
  | Arr a b => fvGe m d a && fvGe m d b
  | All a b => fvGe m d a && fvGe m (d + 1) b

theorem fvGe_zero (d : Nat) (T : Typ) : fvGe 0 d T = true := by
  induction T generalizing d with
  | Top => rfl
  | TVar y => simp [fvGe]; omega
  | Arr a b iha ihb => simp [fvGe, iha, ihb]
  | All a b iha ihb => simp [fvGe, iha, ihb]

theorem fvGe_mono {m m' : Nat} (hm : m' ≤ m) {T : Typ} {d : Nat} (h : fvGe m d T = true) :
    fvGe m' d T = true := by
  induction T generalizing d with
  | Top => rfl
  | TVar y => simp [fvGe] at h ⊢; omega
  | Arr a b iha ihb => simp [fvGe] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | All a b iha ihb => simp [fvGe] at h ⊢; exact ⟨iha h.1, ihb h.2⟩

theorem fvGe_tshift {m : Nat} {T : Typ} {d : Nat} (h : fvGe m d T = true) :
    fvGe (m + 1) d (tshift d T) = true := by
  induction T generalizing d with
  | Top => rfl
  | TVar y => by_cases hy : d ≤ y <;> simp [tshift, fvGe, hy] at h ⊢ <;> omega
  | Arr a b iha ihb => simp [fvGe, tshift] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | All a b iha ihb =>
    simp only [fvGe, tshift, Bool.and_eq_true] at h ⊢
    rw [Nat.add_comm 1 d]
    exact ⟨iha h.1, ihb h.2⟩

/-- `getBound e y` is shifted `y + 1` times. -/
theorem getBound_fvGe : ∀ {e : Env} {y : Nat} {B : Typ}, getBound e y = some B →
    fvGe (y + 1) 0 B = true
  | .Empty, _, _, h => by simp [getBound] at h
  | EVar e _, y, B, h => by
    simp only [getBound] at h
    exact getBound_fvGe h
  | EBound e ty, y, B, h => by
    by_cases hy : y = 0
    · subst hy
      simp only [getBound, ite_true, Option.some.injEq] at h
      subst h
      exact fvGe_tshift (fvGe_zero 0 ty)
    · cases hb : getBound e (y - 1) with
      | none => simp [getBound, hy, hb] at h
      | some B0 =>
        simp only [getBound, hy, ite_false, hb, Option.some.injEq] at h
        subst h
        have := fvGe_tshift (getBound_fvGe hb)
        rwa [show y - 1 + 1 = y by omega] at this

/-- A type whose free variables are all `≥ m` is never a subtype of `TVar i` with `i < m`,
whatever the fuel and the environment. -/
theorem subCheck_tvar_false {m i : Nat} (hi : i < m) :
    ∀ (f : Nat) {e : Env} {S : Typ}, fvGe m 0 S = true → subCheck f e S (TVar i) = false
  | 0, _, _, _ => by simp [subCheck]
  | f + 1, e, S, hS => by
    cases S with
    | Top => rfl
    | TVar x =>
      simp [fvGe] at hS
      rw [subCheck.eq_3 _ _ _ _ (by simp)]
      split
      · rename_i hx; simp at hx; omega
      · cases hb : getBound e x with
        | none => rfl
        | some B => exact subCheck_tvar_false hi f (fvGe_mono (by omega) (getBound_fvGe hb))
    | Arr _ _ => rfl
    | All _ _ => rfl

/-! ## Mismatches refute `subCheck` -/

/-- `Mis p S T`: following one path of constructors shared by `S` (the reduct's side) and `T` (the
input's side), with the polarity starting at `p` and flipped at arrow domains and `All` bounds,
one arrives at polarity `true` at `TVar i` in `S` and `TVar j` in `T` with `j < i`. -/
inductive Mis : Bool → Typ → Typ → Prop
  | tvar {i j : Nat} : j < i → Mis true (TVar i) (TVar j)
  | arrDom {p : Bool} {s1 s2 t1 t2 : Typ} : Mis (!p) s1 t1 → Mis p (Arr s1 s2) (Arr t1 t2)
  | arrCod {p : Bool} {s1 s2 t1 t2 : Typ} : Mis p s2 t2 → Mis p (Arr s1 s2) (Arr t1 t2)
  | allBnd {p : Bool} {s1 s2 t1 t2 : Typ} : Mis (!p) s1 t1 → Mis p (All s1 s2) (All t1 t2)
  | allBody {p : Bool} {s1 s2 t1 t2 : Typ} : Mis p s2 t2 → Mis p (All s1 s2) (All t1 t2)

/-- A mismatch at polarity `true` refutes `S <: T`, at polarity `false` it refutes `T <: S`, at
every fuel and in every environment. -/
theorem Mis.subCheck_false {p : Bool} {S T : Typ} (h : Mis p S T) :
    ∀ (f : Nat) (e : Env), (if p then subCheck f e S T else subCheck f e T S) = false := by
  induction h with
  | tvar hji =>
    intro f e
    exact subCheck_tvar_false hji f (by simp [fvGe] <;> omega)
  | arrDom _ ih =>
    intro f e
    cases f with
    | zero => split <;> simp [subCheck]
    | succ f => have := ih f e; rename_i p _ _ _ _ _; cases p <;> simp_all [subCheck]
  | arrCod _ ih =>
    intro f e
    cases f with
    | zero => split <;> simp [subCheck]
    | succ f => have := ih f e; rename_i p _ _ _ _ _; cases p <;> simp_all [subCheck]
  | allBnd _ ih =>
    intro f e
    cases f with
    | zero => split <;> simp [subCheck]
    | succ f => have := ih f e; rename_i p _ _ _ _ _; cases p <;> simp_all [subCheck]
  | allBody _ ih =>
    intro f e
    cases f with
    | zero => split <;> simp [subCheck]
    | succ f =>
      rename_i p s1 s2 t1 t2 _
      cases p
      · have := ih f (EBound e s1); simp_all [subCheck]
      · have := ih f (EBound e t1); simp_all [subCheck]

/-! ## Iterated shifts -/

/-- `shiftN c n T`: the free variables `≥ c` of `T` raised by `n` (`tshift c` iterated `n`
times, `tshift_shiftN`). -/
def shiftN (c n : Nat) : Typ → Typ
  | Top => Top
  | TVar y => if c ≤ y then TVar (y + n) else TVar y
  | Arr a b => Arr (shiftN c n a) (shiftN c n b)
  | All a b => All (shiftN c n a) (shiftN (c + 1) n b)

theorem shiftN_zero (c : Nat) (T : Typ) : shiftN c 0 T = T := by
  induction T generalizing c with
  | TVar y => simp [shiftN]
  | _ => simp_all [shiftN]

theorem tshift_shiftN (c n : Nat) (T : Typ) : tshift c (shiftN c n T) = shiftN c (n + 1) T := by
  induction T generalizing c with
  | Top => rfl
  | TVar y =>
    by_cases hy : c ≤ y
    · simp [shiftN, tshift, hy, show c ≤ y + n by omega]; omega
    · simp [shiftN, tshift, hy]
  | Arr a b iha ihb => simp [shiftN, tshift, iha, ihb]
  | All a b iha ihb => simp [shiftN, tshift, iha, Nat.add_comm 1 c, ihb]

theorem tshift_zero_eq_shiftN (T : Typ) : tshift 0 T = shiftN 0 1 T := by
  rw [← tshift_shiftN, shiftN_zero]

/-! ## The mismatches the bug creates -/

/-- At a free variable of `A` of polarity `q` (counted from the copy's root, with cutoff `c`), the
reduct's copy `↑ᵉ⁺ᵈ_s (↑ᵈ_xs A)` has a strictly larger index than the input's copy `A`. -/
theorem mis_copy {xs s e c : Nat} (hc : 1 ≤ xs ∨ (e ≤ c ∧ 1 ≤ s)) :
    ∀ (A : Typ) (d : Nat) (q : Bool), hasFreeAt (c + d) q A = true →
      Mis q (shiftN (e + d) s (shiftN d xs A)) A
  | Top, _, _, h => by simp [hasFreeAt] at h
  | TVar m, d, q, h => by
    simp only [hasFreeAt, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hm⟩ := h
    simp only [shiftN, show d ≤ m by omega, ite_true]
    split
    · exact Mis.tvar (by omega)
    · exact Mis.tvar (by omega)
  | Arr a b, d, q, h => by
    simp only [hasFreeAt, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Mis.arrDom (mis_copy hc a d (!q) h)
    · exact Mis.arrCod (mis_copy hc b d q h)
  | All a b, d, q, h => by
    simp only [hasFreeAt, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Mis.allBnd (mis_copy hc a d (!q) h)
    · exact Mis.allBody (mis_copy hc b (d + 1) q h)

theorem not_beq_eq (pos q : Bool) : (!(pos == q)) = ((!pos) == q) := by
  cases pos <;> cases q <;> rfl

/-- **Annotations.** If the redex variable (`TVar (nt + e)` at `All`-depth `e` of the annotation)
occurs at polarity `pos`, and `A` has a free variable at polarity `q`, the reduct's annotation
`tsubst ann nt (↑ⁿᵗ A)` and the input's `tsubst ann nt A` mismatch at polarity `pos == q`. -/
theorem mis_ann {A : Typ} {nt : Nat} (hnt : 1 ≤ nt) {q : Bool} (hA : hasFreeAt 0 q A = true) :
    ∀ (ann : Typ) (e : Nat) (pos : Bool), occursAt (nt + e) pos ann = true →
      Mis (pos == q) (tsubst ann (nt + e) (shiftN 0 nt A)) (tsubst ann (nt + e) A)
  | Top, _, _, h => by simp [occursAt] at h
  | TVar y, e, pos, h => by
    simp only [occursAt, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := mis_copy (xs := nt) (s := 0) (e := 0) (c := 0) (Or.inl hnt) A 0 q (by simpa using hA)
    simpa [tsubst, shiftN_zero] using this
  | Arr a b, e, pos, h => by
    simp only [occursAt, Bool.or_eq_true] at h
    simp only [tsubst]
    rcases h with h | h
    · exact Mis.arrDom (by rw [not_beq_eq]; exact mis_ann hnt hA a e (!pos) h)
    · exact Mis.arrCod (mis_ann hnt hA b e pos h)
  | All a b, e, pos, h => by
    simp only [occursAt, Bool.or_eq_true] at h
    simp only [tsubst, show 1 + (nt + e) = nt + (e + 1) by omega]
    rcases h with h | h
    · exact Mis.allBnd (by rw [not_beq_eq]; exact mis_ann hnt hA a e (!pos) h)
    · exact Mis.allBody (mis_ann hnt hA b (e + 1) pos h)

/-- **The head's result type.** `ty` is written after `xs` of the body's `nt = xs + s` type
abstractions; the input's type has `tsubst (↑ˢ ty) nt A`, the reduct's `↑ˢ (tsubst ty xs (↑ˣˢ A))`
(here at `All`-depth `e` of `ty`, cutoff `e` for the shift). -/
theorem mis_result {A : Typ} {nt xs s : Nat} (hns : nt = xs + s) :
    ∀ (ty : Typ) (e : Nat) (pos : Bool), resultHit A nt xs (xs + e) pos e ty = true →
      Mis pos (shiftN e s (tsubst ty (xs + e) (shiftN 0 xs A))) (tsubst (shiftN e s ty) (nt + e) A)
  | Top, _, _, h => by simp [resultHit] at h
  | TVar y, e, pos, h => by
    simp only [resultHit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hnt⟩, hA⟩ := h
    have hc : 1 ≤ xs ∨ (e ≤ (if 1 ≤ xs then 0 else e) ∧ 1 ≤ s) := by
      by_cases hx : 1 ≤ xs
      · exact Or.inl hx
      · exact Or.inr ⟨by simp [hx], by omega⟩
    have := mis_copy hc A 0 pos hA
    simp only [tsubst, shiftN, Nat.lt_irrefl, ite_false, ite_true, show e ≤ xs + e by omega]
    have h1 : ¬ xs + e + s < nt + e := by omega
    have h2 : xs + e + s = nt + e := by omega
    simpa [h1, h2] using this
  | Arr a b, e, pos, h => by
    simp only [resultHit, Bool.or_eq_true] at h
    simp only [tsubst, shiftN]
    rcases h with h | h
    · exact Mis.arrDom (mis_result hns a e (!pos) h)
    · exact Mis.arrCod (mis_result hns b e pos h)
  | All a b, e, pos, h => by
    simp only [resultHit, Bool.or_eq_true] at h
    simp only [tsubst, shiftN, show 1 + (xs + e) = xs + (e + 1) by omega,
      show 1 + (nt + e) = nt + (e + 1) by omega]
    rcases h with h | h
    · exact Mis.allBnd (mis_result hns a e (!pos) h)
    · exact Mis.allBody (mis_result hns b (e + 1) pos h)

/-! ## The two environments of the body walk -/

/-- The input's body walk runs in `Γi` (with the redex variable bound), the reduct's in `Γr`.
`absAnns` / `tabsBnds` are `bodyHit`'s accumulators (`nt` type abstractions so far). A term
variable bound by an `Abs` annotated `ann` after `xr` type abstractions has, in `Γi`, the type
`↑ⁿᵗ⁻ˣʳ ann`, and in `Γr` the type `↑ⁿᵗ⁻ˣʳ (tsubst ann xr (↑ˣʳ A))`; likewise for type variables
and their bounds. -/
structure Inv (A : Typ) (Γi Γr : Env) (absAnns : List (Typ × Nat)) (tabsBnds : List Typ)
    (nt : Nat) : Prop where
  var : ∀ j ann xr, absAnns[j]? = some (ann, xr) → xr ≤ nt ∧
    getVar Γi j = some (shiftN 0 (nt - xr) ann) ∧
    getVar Γr j = some (shiftN 0 (nt - xr) (tsubst ann xr (shiftN 0 xr A)))
  bound : ∀ i bnd, tabsBnds[i]? = some bnd → i < nt ∧
    getBound Γi i = some (shiftN 0 (i + 1) bnd) ∧
    getBound Γr i = some (shiftN 0 (i + 1) (tsubst bnd (nt - 1 - i) (shiftN 0 (nt - 1 - i) A)))

theorem Inv.nil (A : Typ) (Γi Γr : Env) : Inv A Γi Γr [] [] 0 :=
  ⟨fun _ _ _ h => by simp at h, fun _ _ h => by simp at h⟩

theorem Inv.abs {A : Typ} {Γi Γr : Env} {aa : List (Typ × Nat)} {tb : List Typ} {nt : Nat}
    (h : Inv A Γi Γr aa tb nt) (ann : Typ) :
    Inv A (EVar Γi ann) (EVar Γr (tsubst ann nt (shiftN 0 nt A))) ((ann, nt) :: aa) tb nt := by
  refine ⟨fun j ann' xr hj => ?_, fun i bnd hi => ?_⟩
  · cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      simp [getVar, shiftN_zero]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      simpa [getVar] using h.var j ann' xr hj
  · simpa [getBound] using h.bound i bnd hi

theorem Inv.tabs {A : Typ} {Γi Γr : Env} {aa : List (Typ × Nat)} {tb : List Typ} {nt : Nat}
    (h : Inv A Γi Γr aa tb nt) (bnd : Typ) :
    Inv A (EBound Γi bnd) (EBound Γr (tsubst bnd nt (shiftN 0 nt A))) aa (bnd :: tb) (nt + 1) := by
  refine ⟨fun j ann xr hj => ?_, fun i bnd' hi => ?_⟩
  · obtain ⟨hxr, h1, h2⟩ := h.var j ann xr hj
    refine ⟨by omega, ?_, ?_⟩
    · simp [getVar, h1, tshift_shiftN, show nt + 1 - xr = nt - xr + 1 by omega]
    · simp [getVar, h2, tshift_shiftN, show nt + 1 - xr = nt - xr + 1 by omega]
  · cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp [getBound, tshift_zero_eq_shiftN]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      obtain ⟨hi', h1, h2⟩ := h.bound i bnd' hi
      refine ⟨by omega, ?_, ?_⟩
      · simp [getBound, h1, tshift_shiftN]
      · simp [getBound, h2, tshift_shiftN, show nt - (i + 1) = nt - 1 - i by omega]

/-! ## The buggy code on binder chains -/

theorem fromMaybe_pstep_abs (a : Typ) (t : Term) :
    fromMaybe (Abs a t) (pstep (Abs a t)) = Abs a (fromMaybe t (pstep t)) := by
  rw [pstep.eq_1]; cases pstep t <;> rfl

theorem fromMaybe_pstep_tabs (a : Typ) (t : Term) :
    fromMaybe (TAbs a t) (pstep (TAbs a t)) = TAbs a (fromMaybe t (pstep t)) := by
  rw [pstep.eq_4]; cases pstep t <;> rfl

theorem fromMaybe_pstep_app_var (j : Nat) (u : Term) :
    fromMaybe (App (Var j) u) (pstep (App (Var j) u)) = App (Var j) (fromMaybe u (pstep u)) := by
  rw [pstep.eq_3 _ _ (fun _ _ h => by cases h)]
  cases pstep u <;> rfl

theorem promoteTVar_nonvar {f : Nat} {e : Env} {T R : Typ} (hT : ∀ y, T ≠ TVar y)
    (h : promoteTVar f e T = some R) : R = T := by
  cases f with
  | zero => simp [promoteTVar] at h
  | succ f =>
    cases T with
    | TVar y => exact absurd rfl (hT y)
    | _ => simp only [promoteTVar] at h; split at h <;> simp_all

theorem promoteTVar_tvar {f : Nat} {e : Env} {i : Nat} {R : Typ}
    (h : promoteTVar f e (TVar i) = some R) :
    ∃ f' B, f = f' + 1 ∧ getBound e i = some B ∧ promoteTVar f' e B = some R := by
  cases f with
  | zero => simp [promoteTVar] at h
  | succ f =>
    simp only [promoteTVar] at h
    split at h
    · rename_i B hB; exact ⟨f, B, rfl, hB, h⟩
    · simp at h

theorem getTyp_var {f : Nat} {e : Env} {j : Nat} {T : Typ} (h : getTyp f e (Var j) = some T) :
    getVar e j = some T := by
  simp only [getTyp] at h; split at h <;> simp_all

theorem getTyp_abs {f : Nat} {e : Env} {a : Typ} {t : Term} {T : Typ}
    (h : getTyp f e (Abs a t) = some T) : ∃ T2, getTyp f (EVar e a) t = some T2 ∧ T = Arr a T2 := by
  simp only [getTyp] at h; split at h <;> simp_all

theorem getTyp_tabs {f : Nat} {e : Env} {a : Typ} {t : Term} {T : Typ}
    (h : getTyp f e (TAbs a t) = some T) :
    ∃ T2, getTyp f (EBound e a) t = some T2 ∧ T = All a T2 := by
  simp only [getTyp] at h; split at h <;> simp_all

theorem getTyp_app {f : Nat} {e : Env} {t1 t2 : Term} {T : Typ}
    (h : getTyp f e (App t1 t2) = some T) :
    ∃ T1 D, getTyp f e t1 = some T1 ∧ promoteTVar f e T1 = some (Arr D T) := by
  simp only [getTyp] at h
  split at h
  · simp at h
  · rename_i T1 h1
    split at h
    · rename_i D C hp
      split at h
      · split at h
        · cases h; exact ⟨T1, D, h1, hp⟩
        · simp at h
      · simp at h
    · simp at h

theorem getTyp_tapp {f : Nat} {e : Env} {t1 : Term} {S T : Typ}
    (h : getTyp f e (TApp t1 S) = some T) :
    ∃ T1 B R, getTyp f e t1 = some T1 ∧ promoteTVar f e T1 = some (All B R) ∧
      T = tsubst R 0 S := by
  simp only [getTyp] at h
  split at h
  · rename_i T1 h1
    split at h
    · rename_i B R hp
      split at h
      · cases h; exact ⟨T1, B, R, h1, hp, rfl⟩
      · simp at h
    · simp at h
  · simp at h

/-- The result type of a head `App (Var j) u`: `promoteTVar` of `Var j`'s type, to an arrow. -/
theorem app_var_result {f : Nat} {e : Env} {j : Nat} {u : Term} {T : Typ}
    (h : getTyp f e (App (Var j) u) = some T) :
    ∃ U D, getVar e j = some U ∧ promoteTVar f e U = some (Arr D T) := by
  obtain ⟨U, D, h1, h2⟩ := getTyp_app h
  exact ⟨U, D, getTyp_var h1, h2⟩

/-! ## The body of the redex -/

/-- At a head (not a binder), `bodyHit` reads the head's `resultSource`. -/
theorem bodyHit_head {a : Typ} {aa : List (Typ × Nat)} {tb : List Typ} {nt : Nat} {hd : Term}
    (h1 : ∀ ann t, hd = Abs ann t → False) (h2 : ∀ bnd t, hd = TAbs bnd t → False)
    (h : bodyHit a aa tb nt hd = true) :
    ∃ ty xs, resultSource aa tb nt hd = some (ty, xs) ∧ resultHit a nt xs xs true 0 ty = true := by
  rw [bodyHit.eq_3 _ _ _ _ _ h1 h2] at h
  split at h
  · rename_i ty xs hs; exact ⟨ty, xs, hs, h⟩
  · simp at h

/-- The two sources of a head `App (Var j) u`'s result type. -/
theorem resultSource_app_var {aa : List (Typ × Nat)} {tb : List Typ} {nt j : Nat} {u : Term}
    {ty : Typ} {xs : Nat} (h : resultSource aa tb nt (App (Var j) u) = some (ty, xs)) :
    (∃ d, aa[j]? = some (Arr d ty, xs)) ∨
      ∃ y xr d, aa[j]? = some (TVar y, xr) ∧ y < xr ∧ tb[y + (nt - xr)]? = some (Arr d ty) ∧
        xs = xr - 1 - y := by
  rw [resultSource.eq_2] at h
  split at h
  · rename_i d c xr hj
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨d, hj⟩
  · rename_i y xr hj
    split at h
    · rename_i hy
      split at h
      · rename_i d c hb
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr ⟨y, xr, d, hj, hy, hb, rfl⟩
      · simp at h
    · simp at h
  · simp at h

/-- On a hit body (a binder chain to a head), the reduct's body type mismatches the input's, at
polarity `true`: `Tb'` (the reduct, `substTyp body' nt (↑ⁿᵗ A)`) against `tsubst Tb nt A`. -/
theorem body_mis {A : Typ} : ∀ (body : Term) (aa : List (Typ × Nat)) (tb : List Typ) (nt : Nat)
    (Γi Γr : Env) (f1 f2 : Nat) (Tb Tb' : Typ),
    Inv A Γi Γr aa tb nt → isChainToHead body = true → bodyHit A aa tb nt body = true →
    getTyp f1 Γi body = some Tb →
    getTyp f2 Γr (substTyp (fromMaybe body (pstep body)) nt (shiftN 0 nt A)) = some Tb' →
    Mis true Tb' (tsubst Tb nt A)
  | Var j, aa, tb, nt, Γi, Γr, f1, f2, Tb, Tb', hI, _, hhit, hi, hr => by
    obtain ⟨ann, xr, hj, hhit⟩ := bodyHit_head (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) hhit
    simp only [resultSource] at hj
    obtain ⟨hxr, h1, h2⟩ := hI.var j ann xr hj
    have hi' := getTyp_var hi
    have hr' := getTyp_var (f := f2) (e := Γr) (j := j)
      (by rw [show fromMaybe (Var j) (pstep (Var j)) = Var j from rfl] at hr; exact hr)
    rw [h1, Option.some.injEq] at hi'
    rw [h2, Option.some.injEq] at hr'
    subst hi' hr'
    exact mis_result (xs := xr) (s := nt - xr) (by omega) ann 0 true hhit
  | App t1 u, aa, tb, nt, Γi, Γr, f1, f2, Tb, Tb', hI, hch, hhit, hi, hr => by
    cases t1 with
    | Var j =>
      rw [fromMaybe_pstep_app_var] at hr
      simp only [substTyp] at hr
      obtain ⟨Ui, Di, hvi, hpi⟩ := app_var_result hi
      obtain ⟨Ur, Dr, hvr, hpr⟩ := app_var_result hr
      obtain ⟨ty, xs, hsrc, hhit⟩ := bodyHit_head (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) hhit
      rcases resultSource_app_var hsrc with ⟨d0, hj⟩ | ⟨y, xr, d, hj, hy, hb, rfl⟩
      · obtain ⟨hxr, h1, h2⟩ := hI.var j _ _ hj
        rw [h1, Option.some.injEq] at hvi
        rw [h2, Option.some.injEq] at hvr
        subst hvi hvr
        simp only [shiftN, tsubst] at hpi hpr
        have ei := promoteTVar_nonvar (by simp) hpi
        have er := promoteTVar_nonvar (by simp) hpr
        simp only [Typ.Arr.injEq] at ei er
        rw [ei.2, er.2]
        exact mis_result (xs := xs) (s := nt - xs) (by omega) ty 0 true hhit
      · obtain ⟨hxr, h1, h2⟩ := hI.var j _ _ hj
        obtain ⟨hlt, hb1, hb2⟩ := hI.bound _ _ hb
        rw [h1, Option.some.injEq] at hvi
        rw [h2, Option.some.injEq] at hvr
        subst hvi hvr
        simp only [shiftN, tsubst, hy, ite_true, Nat.zero_le] at hpi hpr
        obtain ⟨_, Bi, _, hBi, hpi'⟩ := promoteTVar_tvar hpi
        obtain ⟨_, Br, _, hBr, hpr'⟩ := promoteTVar_tvar hpr
        rw [hb1, Option.some.injEq] at hBi
        rw [hb2, Option.some.injEq] at hBr
        subst hBi hBr
        simp only [shiftN, tsubst] at hpi' hpr'
        have ei := promoteTVar_nonvar (by simp) hpi'
        have er := promoteTVar_nonvar (by simp) hpr'
        simp only [Typ.Arr.injEq] at ei er
        rw [ei.2, er.2, show nt - 1 - (y + (nt - xr)) = xr - 1 - y by omega]
        exact mis_result (xs := xr - 1 - y) (s := y + (nt - xr) + 1) (by omega) ty 0 true hhit
    | _ => simp [isChainToHead] at hch
  | Abs ann t, aa, tb, nt, Γi, Γr, f1, f2, Tb, Tb', hI, hch, hhit, hi, hr => by
    rw [fromMaybe_pstep_abs] at hr
    simp only [substTyp] at hr
    obtain ⟨T2, hi2, rfl⟩ := getTyp_abs hi
    obtain ⟨T2', hr2, rfl⟩ := getTyp_abs hr
    simp only [bodyHit, Bool.or_eq_true] at hhit
    simp only [tsubst]
    rcases hhit with hann | hhit
    · simp only [annHit, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hann
      obtain ⟨hnt, ⟨hocc, hA⟩ | ⟨hocc, hA⟩⟩ := hann
      · exact Mis.arrDom (mis_ann hnt hA ann 0 true hocc)
      · exact Mis.arrDom (mis_ann hnt hA ann 0 false hocc)
    · exact Mis.arrCod (body_mis t _ tb nt _ _ f1 f2 T2 T2' (hI.abs ann)
        (by simpa [isChainToHead] using hch) hhit hi2 hr2)
  | TAbs bnd t, aa, tb, nt, Γi, Γr, f1, f2, Tb, Tb', hI, hch, hhit, hi, hr => by
    rw [fromMaybe_pstep_tabs] at hr
    simp only [substTyp, tshift_shiftN, show 1 + nt = nt + 1 by omega] at hr
    obtain ⟨T2, hi2, rfl⟩ := getTyp_tabs hi
    obtain ⟨T2', hr2, rfl⟩ := getTyp_tabs hr
    simp only [bodyHit, Bool.or_eq_true] at hhit
    simp only [tsubst, show 1 + nt = nt + 1 by omega]
    rcases hhit with hann | hhit
    · simp only [annHit, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hann
      obtain ⟨hnt, ⟨hocc, hA⟩ | ⟨hocc, hA⟩⟩ := hann
      · exact Mis.allBnd (mis_ann hnt hA bnd 0 true hocc)
      · exact Mis.allBnd (mis_ann hnt hA bnd 0 false hocc)
    · exact Mis.allBody (body_mis t aa _ (nt + 1) _ _ f1 f2 T2 T2' (hI.tabs bnd)
        (by simpa [isChainToHead] using hch) hhit hi2 hr2)
  | TApp _ _, _, _, _, _, _, _, _, _, _, _, hch, _, _, _ => by simp [isChainToHead] at hch

/-! ## The spine and the verdict -/

/-- A member steps, and if its reduct has a type at all, that type mismatches the input's at
polarity `true` (in any environment `Γ` for the spine, at any fuels). -/
theorem outer_mis : ∀ (t : Term) (Γ : Env), outerHit t = true →
    ∃ t', pstep t = some t' ∧ ∀ f1 f2 T T', getTyp f1 Γ t = some T → getTyp f2 Γ t' = some T' →
      Mis true T' T
  | Var _, _, h => by simp [outerHit] at h
  | App _ _, _, h => by simp [outerHit] at h
  | Abs a t, Γ, h => by
    obtain ⟨t', hs, hm⟩ := outer_mis t (EVar Γ a) (by simpa [outerHit] using h)
    refine ⟨Abs a t', by rw [pstep.eq_1, hs]; rfl, fun f1 f2 T T' hT hT' => ?_⟩
    obtain ⟨T2, h2, rfl⟩ := getTyp_abs hT
    obtain ⟨T2', h2', rfl⟩ := getTyp_abs hT'
    exact Mis.arrCod (hm f1 f2 T2 T2' h2 h2')
  | TAbs a t, Γ, h => by
    obtain ⟨t', hs, hm⟩ := outer_mis t (EBound Γ a) (by simpa [outerHit] using h)
    refine ⟨TAbs a t', by rw [pstep.eq_4, hs]; rfl, fun f1 f2 T T' hT hT' => ?_⟩
    obtain ⟨T2, h2, rfl⟩ := getTyp_tabs hT
    obtain ⟨T2', h2', rfl⟩ := getTyp_tabs hT'
    exact Mis.allBody (hm f1 f2 T2 T2' h2 h2')
  | TApp t1 A, Γ, h => by
    cases t1 with
    | TAbs B body =>
      simp only [outerHit, Bool.and_eq_true] at h
      refine ⟨_, pstep.eq_5 B body A, fun f1 f2 T T' hT hT' => ?_⟩
      obtain ⟨T1, B', R, h1, hp, rfl⟩ := getTyp_tapp hT
      obtain ⟨Tb, hb, rfl⟩ := getTyp_tabs h1
      have := promoteTVar_nonvar (by simp) hp
      simp only [Typ.All.injEq] at this
      rw [this.2]
      exact body_mis body [] [] 0 (EBound Γ B) Γ f1 f2 Tb T' (Inv.nil A _ _) h.1 h.2 hb
        (by rw [shiftN_zero]; exact hT')
    | _ => simp [outerHit] at h

/-- **BS**: on a valid member, P (on the buggy code) fails. The reduct's `typeCheck` is false at
every fuel, not only at 1000. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hv
  obtain ⟨t', hst, hmis⟩ := outer_mis x.t .Empty hm
  intro hP
  simp only [P, Etna.Holds] at hP
  apply hP
  simp only [SpecSb_tsubst_all_no_tshift.prop_SinglePreserve, hT, hst, mtypeCheck, typeCheck,
    Option.some.injEq]
  split
  · rename_i T' hT'
    simpa using (hmis 40 1000 T T' hT hT').subCheck_false 1000 .Empty
  · rfl

end SystemF.Claims.tsubst_all_no_tshift.BS
