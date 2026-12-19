import EtnaLean.SystemF.Claims.tshift_tvar_no_incr.Pred
/-!
# SystemF/tshift_tvar_no_incr: the buggy helpers, and failing leaf comparisons

The mutant's `tshift` is the identity (`tshift_id`), so the buggy `tsubst T k S` replaces each
leaf `TVar n` (under `p` quantifiers of `T`) by `sl k S p n` and inserts `S` unshifted: it is a
*leaf map* `lmap (sl k S) 0 T` (`tsubst_eq_lmap`). Leaf maps keep the skeleton of a type, so
`subCheck` between two leaf maps of the same type `a` is a conjunction over the skeleton of `a`,
and fails as soon as one leaf comparison fails (`subCheck_lmap_false`). The leaf comparisons
that b's `tvarNotBelow` / `notBelowTVar` describe fail for every fuel
(`subCheck_tvar_false`, `subCheck_below_tvar_false`), given that the environment's bounds agree
with b's list `bs` on head constructors (`BndAgree`).
-/

namespace SystemF.Claims.tshift_tvar_no_incr
open SystemF Typ Term Env

namespace Sb
export SystemF.Sb_tshift_tvar_no_incr (tshift shift shiftTyp tsubst subst substTyp fromMaybe pstep
  getVar getBound wfTyp wfEnv promoteTVar subCheck getTyp typeCheck)
end Sb

/-! ## The buggy `tshift` is the identity -/

theorem tshift_id (x : Nat) (T : Typ) : Sb.tshift x T = T := by
  induction T generalizing x <;> simp [Sb_tshift_tvar_no_incr.tshift, *]

theorem getVar_ebound (e : Env) (b : Typ) (j : Nat) : Sb.getVar (EBound e b) j = Sb.getVar e j := by
  simp only [Sb_tshift_tvar_no_incr.getVar, tshift_id]
  cases Sb.getVar e j <;> rfl

theorem getVar_evar_zero (e : Env) (a : Typ) : Sb.getVar (EVar e a) 0 = some a := rfl

theorem getVar_evar_succ (e : Env) (a : Typ) (j : Nat) :
    Sb.getVar (EVar e a) (j + 1) = Sb.getVar e j := rfl

theorem getBound_evar (e : Env) (a : Typ) (i : Nat) :
    Sb.getBound (EVar e a) i = Sb.getBound e i := rfl

theorem getBound_ebound_zero (e : Env) (b : Typ) : Sb.getBound (EBound e b) 0 = some b := by
  simp [Sb_tshift_tvar_no_incr.getBound, tshift_id]

theorem getBound_ebound_succ (e : Env) (b : Typ) (i : Nat) :
    Sb.getBound (EBound e b) (i + 1) = Sb.getBound e i := by
  simp only [Sb_tshift_tvar_no_incr.getBound, tshift_id, Nat.add_one_ne_zero, ite_false,
    Nat.add_sub_cancel]
  cases Sb.getBound e i <;> rfl

/-! ## Leaf maps -/

/-- Replace each leaf `TVar n` of a type under `p` quantifiers (counted from the start depth) by
`f p n`. -/
def lmap (f : Nat → Nat → Typ) : Nat → Typ → Typ
  | _, Top => Top
  | p, TVar n => f p n
  | p, Arr a b => Arr (lmap f p a) (lmap f p b)
  | p, All a b => All (lmap f p a) (lmap f (p + 1) b)

/-- The leaf function of `tsubst _ k S` under `p` quantifiers. -/
def sl (k : Nat) (S : Typ) (p n : Nat) : Typ :=
  if n < k + p then TVar n else if n = k + p then S else TVar (n - 1)

theorem sl_lt {k p n : Nat} (S : Typ) (h : n < k + p) : sl k S p n = TVar n := by
  simp [sl, h]

theorem sl_eq {k p n : Nat} (S : Typ) (h : n = k + p) : sl k S p n = S := by
  simp [sl, h]

theorem sl_gt {k p n : Nat} (S : Typ) (h : k + p < n) : sl k S p n = TVar (n - 1) := by
  simp [sl, show ¬ n < k + p by omega, show n ≠ k + p by omega]

theorem tsubst_eq_lmap' (k : Nat) (S T : Typ) (p : Nat) :
    Sb.tsubst T (k + p) S = lmap (sl k S) p T := by
  induction T generalizing p with
  | Top => rfl
  | TVar n => rfl
  | Arr a b iha ihb => simp [Sb_tshift_tvar_no_incr.tsubst, lmap, ← iha, ← ihb]
  | All a b iha ihb =>
    simp only [Sb_tshift_tvar_no_incr.tsubst, lmap, ← iha, ← ihb, tshift_id]
    congr 2; omega

theorem tsubst_eq_lmap (T : Typ) (k : Nat) (S : Typ) : Sb.tsubst T k S = lmap (sl k S) 0 T :=
  tsubst_eq_lmap' k S T 0

theorem lmap_comp (f g : Nat → Nat → Typ) (T : Typ) (p : Nat) :
    lmap g p (lmap f p T) = lmap (fun q n => lmap g q (f q n)) p T := by
  induction T generalizing p <;> simp [lmap, *]

theorem lmap_shift (f : Nat → Nat → Typ) (T : Typ) (p c : Nat) :
    lmap f (p + c) T = lmap (fun q n => f (q + c) n) p T := by
  induction T generalizing p with
  | Top => rfl
  | TVar n => rfl
  | Arr a b iha ihb => simp [lmap, iha, ihb]
  | All a b iha ihb =>
    simp only [lmap, iha]
    rw [show p + c + 1 = (p + 1) + c by omega, ihb]

theorem lmap_tvar (T : Typ) (p : Nat) : lmap (fun _ n => TVar n) p T = T := by
  induction T generalizing p <;> simp [lmap, *]

/-- `b`'s `closedTyp S d`: a buggy `tsubst` at or above depth `d` leaves `S` alone. -/
theorem tsubst_closed (S : Typ) (d : Nat) (h : closedTyp S d = true) (k : Nat) (P : Typ) :
    lmap (sl k P) d S = S := by
  induction S generalizing d with
  | Top => rfl
  | TVar n =>
    simp only [closedTyp, decide_eq_true_eq] at h
    have hk : n < k + d := by omega
    simp [lmap, sl, hk]
  | Arr a b iha ihb =>
    simp only [closedTyp, Bool.and_eq_true] at h
    simp [lmap, iha d h.1, ihb d h.2]
  | All a b iha ihb =>
    simp only [closedTyp, Bool.and_eq_true] at h
    simp [lmap, iha d h.1, ihb (d + 1) h.2]

/-! ## Head constructors -/

/-- `boundClash` sees only head constructors, which a leaf map keeps on a non-variable type. -/
theorem boundClash_lmap (f : Nat → Nat → Typ) (p : Nat) (a hi : Typ)
    (h : boundClash a hi = true) : boundClash (lmap f p a) hi = true := by
  cases a <;> cases hi <;> simp_all [boundClash, lmap]

/-- The bounds of `e` (as the buggy `getBound` returns them) have the head constructors of b's
list `bs` wherever b relies on them (`boundClash`). -/
def BndAgree (e : Env) (bs : List Typ) : Prop :=
  ∀ i b b' hi, bs[i]? = some b → Sb.getBound e i = some b' → boundClash b hi = true →
    boundClash b' hi = true

theorem BndAgree.empty : BndAgree .Empty [] := by
  intro i b b' hi h; simp at h

theorem BndAgree.cons {e : Env} {bs : List Typ} (h : BndAgree e bs) (a b : Typ)
    (hab : ∀ hi, boundClash a hi = true → boundClash b hi = true) :
    BndAgree (EBound e b) (a :: bs) := by
  intro i c c' hi hc hc' hcl
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
    rw [getBound_ebound_zero, Option.some.injEq] at hc'
    subst hc hc'; exact hab hi hcl
  | succ i =>
    simp only [List.getElem?_cons_succ] at hc
    rw [getBound_ebound_succ] at hc'
    exact h i c c' hi hc hc' hcl

theorem BndAgree.evar {e : Env} {bs : List Typ} (h : BndAgree e bs) (a : Typ) :
    BndAgree (EVar e a) bs := by
  intro i c c' hi hc hc' hcl
  rw [getBound_evar] at hc'
  exact h i c c' hi hc hc' hcl

/-! ## Failing leaf comparisons -/

theorem subCheck_clash (n : Nat) (e : Env) (b hi : Typ) (h : boundClash b hi = true) :
    Sb.subCheck n e b hi = false := by
  cases n with
  | zero => rfl
  | succ n => cases b <;> cases hi <;> simp_all [boundClash, Sb_tshift_tvar_no_incr.subCheck]

theorem subCheck_tvar_false {e : Env} {bs : List Typ} (he : BndAgree e bs) (n i : Nat) (hi : Typ)
    (h : tvarNotBelow bs i hi = true) : Sb.subCheck n e (TVar i) hi = false := by
  simp only [tvarNotBelow, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨htop, hvar⟩, hb⟩ := h
  cases n with
  | zero => rfl
  | succ n =>
    cases hbi : bs[i]? with
    | none => simp [hbi] at hb
    | some b =>
      simp only [hbi] at hb
      have hstep : ∀ b', Sb.getBound e i = some b' → Sb.subCheck n e b' hi = false :=
        fun b' hg => subCheck_clash n e b' hi (he i b b' hi hbi hg hb)
      cases hg : Sb.getBound e i with
      | none =>
        cases hi with
        | Top => exact absurd rfl htop
        | TVar k =>
          have hik : i ≠ k := fun h => hvar (h ▸ rfl)
          simp_all [Sb_tshift_tvar_no_incr.subCheck]
        | _ => simp_all [Sb_tshift_tvar_no_incr.subCheck]
      | some b' =>
        have := hstep b' hg
        cases hi with
        | Top => exact absurd rfl htop
        | TVar k =>
          have hik : i ≠ k := fun h => hvar (h ▸ rfl)
          simp_all [Sb_tshift_tvar_no_incr.subCheck]
        | _ => simp_all [Sb_tshift_tvar_no_incr.subCheck]

theorem subCheck_below_tvar_false {e : Env} {bs : List Typ} (he : BndAgree e bs) (n : Nat)
    (lo : Typ) (k : Nat) (h : notBelowTVar bs lo k = true) : Sb.subCheck n e lo (TVar k) = false := by
  cases lo with
  | TVar i => exact subCheck_tvar_false he n i (TVar k) h
  | _ => cases n <;> rfl

/-! ## Comparing two leaf maps of one type -/

/-- The comparison `subCheck` makes at polarity `co`: `A <: B` if covariant, `B <: A` if not. -/
def cmp (n : Nat) (e : Env) (co : Bool) (A B : Typ) : Bool :=
  if co then Sb.subCheck n e A B else Sb.subCheck n e B A

/-- If every leaf that `leaf` marks fails its comparison (reduct-side leaf `F q n` against
input-side leaf `G q n`), then comparing the two leaf maps of a type with such a leaf fails. -/
theorem subCheck_lmap_false (F G : Nat → Nat → Typ) (leaf : Bool → Nat → Nat → List Typ → Bool)
    (bs : List Typ)
    (hleaf : ∀ co n q path e fuel, leaf co n q (path ++ bs) = true → BndAgree e (path ++ bs) →
      cmp fuel e co (F q n) (G q n) = false) :
    ∀ (a : Typ) co q path e fuel, someLeaf leaf bs a co q path = true → BndAgree e (path ++ bs) →
      cmp fuel e co (lmap F q a) (lmap G q a) = false := by
  intro a
  induction a with
  | Top => intro co q path e fuel h; simp [someLeaf] at h
  | TVar n => intro co q path e fuel h he; exact hleaf co n q path e fuel h he
  | Arr a b iha ihb =>
    intro co q path e fuel h he
    cases fuel with
    | zero => cases co <;> rfl
    | succ fuel =>
      simp only [someLeaf, Bool.or_eq_true] at h
      have ha := iha (!co) q path e fuel
      have hb := ihb co q path e fuel
      cases co <;> rcases h with h | h <;>
        simp_all [cmp, lmap, Sb_tshift_tvar_no_incr.subCheck]
  | All a b iha ihb =>
    intro co q path e fuel h he
    cases fuel with
    | zero => cases co <;> rfl
    | succ fuel =>
      simp only [someLeaf, Bool.or_eq_true] at h
      have ha := iha (!co) q path e fuel
      have hag : ∀ c, (∀ hi, boundClash a hi = true → boundClash c hi = true) →
          BndAgree (EBound e c) ((a :: path) ++ bs) := fun c hc => he.cons a c hc
      have hb := fun c hc hh => ihb co (q + 1) (a :: path) (EBound e c) fuel hh (hag c hc)
      cases co <;> rcases h with h | h
      · have h1 := ha h he
        simp [cmp] at h1
        simp [cmp, lmap, Sb_tshift_tvar_no_incr.subCheck, h1]
      · have h1 := hb (lmap F q a) (boundClash_lmap F q a) h
        simp [cmp] at h1
        simp [cmp, lmap, Sb_tshift_tvar_no_incr.subCheck, h1]
      · have h1 := ha h he
        simp [cmp] at h1
        simp [cmp, lmap, Sb_tshift_tvar_no_incr.subCheck, h1]
      · have h1 := hb (lmap G q a) (boundClash_lmap G q a) h
        simp [cmp] at h1
        simp [cmp, lmap, Sb_tshift_tvar_no_incr.subCheck, h1]

/-! ## b's leaf cases fail -/

/-- `innerLeafFails`: the reduct reads the leaf as `sl d s` (substituted where it was written, at
inner depth `d`), the input's type as `sl m s` (substituted at the use, under `m > d` inner
binders). -/
theorem inner_leaf (s : Typ) (d m : Nat) (hdm : d < m) (co : Bool) (n q : Nat) (L : List Typ)
    (e : Env) (fuel : Nat) (h : innerLeafFails s d m co n q L = true) (he : BndAgree e L) :
    cmp fuel e co (sl d s q n) (sl m s q n) = false := by
  simp only [innerLeafFails, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  by_cases h1 : n = d + q
  · rw [ite_eq_left h1] at h
    have e1 : sl d s q n = s := sl_eq s h1
    have e2 : sl m s q n = TVar n := sl_lt s (by omega)
    rw [e1, e2]
    cases co
    · exact subCheck_tvar_false he fuel n s (by simpa using h)
    · exact subCheck_below_tvar_false he fuel s n (by simpa using h)
  · rw [ite_eq_right h1] at h
    by_cases h2 : d + q < n ∧ n < m + q
    · rw [ite_eq_left h2] at h
      have e1 : sl d s q n = TVar (n - 1) := sl_gt s (by omega)
      have e2 : sl m s q n = TVar n := sl_lt s (by omega)
      rw [e1, e2]
      cases co
      · exact subCheck_tvar_false he fuel n _ (by simpa using h)
      · exact subCheck_tvar_false he fuel (n - 1) _ (by simpa using h)
    · rw [ite_eq_right h2] at h
      by_cases h3 : n = m + q
      · rw [ite_eq_left h3] at h
        have e1 : sl d s q n = TVar (n - 1) := sl_gt s (by omega)
        have e2 : sl m s q n = s := sl_eq s h3
        rw [e1, e2]
        cases co
        · exact subCheck_below_tvar_false he fuel s (n - 1) (by simpa using h)
        · exact subCheck_tvar_false he fuel (n - 1) s (by simpa using h)
      · rw [ite_eq_right h3] at h; cases h

/-- `outerLeafFails`: the reduct keeps the leaf `TVar n` (written outside the redex), the input's
type reads it as `sl m s`. -/
theorem outer_leaf (s : Typ) (m : Nat) (co : Bool) (n q : Nat) (L : List Typ)
    (e : Env) (fuel : Nat) (h : outerLeafFails s m co n q L = true) (he : BndAgree e L) :
    cmp fuel e co (TVar n) (sl m s q n) = false := by
  simp only [outerLeafFails, beq_iff_eq] at h
  by_cases h1 : n = m + q
  · rw [ite_eq_left h1] at h
    have e2 : sl m s q n = s := sl_eq s h1
    rw [e2]
    cases co
    · exact subCheck_below_tvar_false he fuel s n (by simpa using h)
    · exact subCheck_tvar_false he fuel n s (by simpa using h)
  · rw [ite_eq_right h1] at h
    by_cases h2 : n > m + q
    · rw [ite_eq_left h2] at h
      have e2 : sl m s q n = TVar (n - 1) := sl_gt s (by omega)
      rw [e2]
      cases co
      · exact subCheck_tvar_false he fuel (n - 1) _ (by simpa using h)
      · exact subCheck_tvar_false he fuel n _ (by simpa using h)
    · rw [ite_eq_right h2] at h; cases h

/-- `outsideQuantifier`: leaves of the body of an instantiated quantifier that name a binder
outside it are the leaves `n - 1` of the instantiated type. -/
theorem outside_leaf (leaf : Bool → Nat → Nat → List Typ → Bool) (F G F' G' : Nat → Nat → Typ)
    (hleaf : ∀ co n q L e fuel, leaf co n q L = true → BndAgree e L →
      cmp fuel e co (F q n) (G q n) = false)
    (hF : ∀ q n, q < n → F' q n = F q (n - 1)) (hG : ∀ q n, q < n → G' q n = G q (n - 1)) :
    ∀ co n q L e fuel, outsideQuantifier leaf co n q L = true → BndAgree e L →
      cmp fuel e co (F' q n) (G' q n) = false := by
  intro co n q L e fuel h he
  simp only [outsideQuantifier, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [hF q n h.1, hG q n h.1]
  exact hleaf co (n - 1) q L e fuel h.2 he

theorem closedTyp_mono {S : Typ} {d d' : Nat} (h : closedTyp S d = true) (hd : d ≤ d') :
    closedTyp S d' = true := by
  induction S generalizing d d' with
  | Top => rfl
  | TVar n => simp only [closedTyp, decide_eq_true_eq] at h ⊢; omega
  | Arr a b iha ihb =>
    simp only [closedTyp, Bool.and_eq_true] at h ⊢; exact ⟨iha h.1 hd, ihb h.2 hd⟩
  | All a b iha ihb =>
    simp only [closedTyp, Bool.and_eq_true] at h ⊢; exact ⟨iha h.1 hd, ihb h.2 (by omega)⟩

/-! ## The four failing comparisons b relies on -/

/-- A type written at inner depth `d`, substituted there (reduct) and at the use under `m` inner
binders (input), with an `innerLeafFails` leaf. -/
theorem fails_inner (s : Typ) (d m : Nat) (hdm : d < m) (bs : List Typ) (r : Typ) (e : Env)
    (fuel : Nat) (h : someLeaf (innerLeafFails s d m) bs r true 0 [] = true) (he : BndAgree e bs) :
    Sb.subCheck fuel e (Sb.tsubst r d s) (Sb.tsubst r m s) = false := by
  have := subCheck_lmap_false (sl d s) (sl m s) _ bs
    (fun co n q path e fuel h he => inner_leaf s d m hdm co n q _ e fuel h he) r true 0 [] e fuel h
    (by simpa using he)
  simpa [cmp, tsubst_eq_lmap] using this

/-- A type written outside the redex (kept by the reduct) and substituted at the use under `m`
inner binders (input), with an `outerLeafFails` leaf. -/
theorem fails_outer (s : Typ) (m : Nat) (bs : List Typ) (r : Typ) (e : Env) (fuel : Nat)
    (h : someLeaf (outerLeafFails s m) bs r true 0 [] = true) (he : BndAgree e bs) :
    Sb.subCheck fuel e r (Sb.tsubst r m s) = false := by
  have := subCheck_lmap_false (fun _ n => TVar n) (sl m s) _ bs
    (fun co n q path e fuel h he => outer_leaf s m co n q _ e fuel h he) r true 0 [] e fuel h
    (by simpa using he)
  simpa [cmp, tsubst_eq_lmap, lmap_tvar] using this

/-- The input side of a type application at the use: the quantifier body `r` instantiated with
`Y` and then substituted under `m` inner binders. -/
theorem input_tapp_leaf (s Y : Typ) (m q n : Nat) (h : q < n) :
    lmap (sl m s) q (sl 0 Y q n) = sl m s q (n - 1) := by
  have : sl 0 Y q n = TVar (n - 1) := sl_gt Y (by omega)
  rw [this]; rfl

/-- The same, inside the redex: `r` substituted at inner depth `d` (under its quantifier) and
then instantiated with `X` (`S` closed). -/
theorem fails_inner_tapp (s : Typ) (hs : closedTyp s 0 = true) (d m : Nat) (hdm : d < m)
    (bs : List Typ) (r X Y : Typ) (e : Env) (fuel : Nat)
    (h : someLeaf (outsideQuantifier (innerLeafFails s d m)) bs r true 0 [] = true)
    (he : BndAgree e bs) :
    Sb.subCheck fuel e (Sb.tsubst (Sb.tsubst r (d + 1) s) 0 X) (Sb.tsubst (Sb.tsubst r 0 Y) m s)
      = false := by
  have hF : ∀ q n, q < n → lmap (sl 0 X) q (sl d s (q + 1) n) = sl d s q (n - 1) := by
    intro q n hqn
    by_cases h1 : n < d + (q + 1)
    · have e1 : sl d s (q + 1) n = TVar n := sl_lt s h1
      have e2 : sl d s q (n - 1) = TVar (n - 1) := sl_lt s (by omega)
      rw [e1, e2]; exact sl_gt X (by omega)
    · by_cases h2 : n = d + (q + 1)
      · have e1 : sl d s (q + 1) n = s := sl_eq s h2
        have e2 : sl d s q (n - 1) = s := sl_eq s (by omega)
        rw [e1, e2]; exact tsubst_closed s q (closedTyp_mono hs (Nat.zero_le q)) 0 X
      · have e1 : sl d s (q + 1) n = TVar (n - 1) := sl_gt s (by omega)
        have e2 : sl d s q (n - 1) = TVar (n - 1 - 1) := sl_gt s (by omega)
        rw [e1, e2]; exact sl_gt X (by omega)
  have := subCheck_lmap_false (fun q n => lmap (sl 0 X) q (sl d s (q + 1) n))
    (fun q n => lmap (sl m s) q (sl 0 Y q n)) _ bs
    (fun co n q path e fuel h he => outside_leaf _ (sl d s) (sl m s) _ _
      (fun co n q L e fuel h he => inner_leaf s d m hdm co n q L e fuel h he) hF
      (fun q n hqn => input_tapp_leaf s Y m q n hqn) co n q (path ++ bs) e fuel h he)
    r true 0 [] e fuel h (by simpa using he)
  simp only [cmp, ite_true, ← lmap_comp] at this
  rw [tsubst_eq_lmap _ 0 X, tsubst_eq_lmap' d s r 1, tsubst_eq_lmap (Sb.tsubst r 0 Y),
    tsubst_eq_lmap r 0 Y]
  have hsh := lmap_shift (sl d s) r 0 1
  simp only [Nat.zero_add] at hsh
  rw [hsh]; exact this

/-- A type application through a variable bound outside the redex: the reduct instantiates the
kept quantifier body `r` with `X`. -/
theorem fails_outer_tapp (s : Typ) (m : Nat) (bs : List Typ) (r X Y : Typ) (e : Env) (fuel : Nat)
    (h : someLeaf (outsideQuantifier (outerLeafFails s m)) bs r true 0 [] = true)
    (he : BndAgree e bs) :
    Sb.subCheck fuel e (Sb.tsubst r 0 X) (Sb.tsubst (Sb.tsubst r 0 Y) m s) = false := by
  have hF : ∀ q n, q < n → sl 0 X q n = TVar (n - 1) := by
    intro q n hqn; exact sl_gt X (by omega)
  have := subCheck_lmap_false (sl 0 X) (fun q n => lmap (sl m s) q (sl 0 Y q n)) _ bs
    (fun co n q path e fuel h he => outside_leaf _ (fun _ n => TVar n) (sl m s) _ _
      (fun co n q L e fuel h he => outer_leaf s m co n q L e fuel h he) hF
      (fun q n hqn => input_tapp_leaf s Y m q n hqn) co n q (path ++ bs) e fuel h he)
    r true 0 [] e fuel h (by simpa using he)
  simp only [cmp, ite_true, ← lmap_comp] at this
  rw [tsubst_eq_lmap _ 0 X, tsubst_eq_lmap (Sb.tsubst r 0 Y), tsubst_eq_lmap r 0 Y]
  exact this

end SystemF.Claims.tshift_tvar_no_incr
