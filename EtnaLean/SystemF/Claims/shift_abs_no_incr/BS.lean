import EtnaLean.SystemF.Claims.shift_abs_no_incr.Pred
import EtnaLean.SystemF.Claims.shift_abs_no_incr.Bridge
import EtnaLean.SystemF.Lib.Shift
/-!
# SystemF/shift_abs_no_incr: bug soundness

`member x` finds a λ-redex `App (Abs A body) arg` on a path of `pstep` (through `Abs`, `TAbs`,
non-redex `App`/`TApp` and the bodies of λ-redexes) whose body uses its variable under `c ≥ 1`
unusable term binders and whose argument applies (`App`) or instantiates (`TApp`) a variable `Var y`
bound inside the argument, all of the argument's term binders outside `y`'s being unusable.

The buggy `shift` never raises its cutoff, so `subst` increments every variable of the argument
copy each time it passes a term binder of the body: the copy has `Var (y + c)`, which is captured by
an outer binder of the argument or by a binder of the body, all unusable. The reduct therefore
contains, on a path the type checker must type, an application whose head's type promotes to a
non-arrow (non-quantifier), and `getTyp` fails on the whole reduct.

The proof runs on the reduct only through env-free path predicates indexed by the bound function
`g = getBound e` (term bindings do not change it, so the removed λ binder and the outer λ-redexes
cost nothing):
* `Chain g S R` follows bounds from `S` to the non-variable `R` (`promoteTVar` without fuel or
  well-formedness), `NoUsable tapp g A`: every chain end of `A` is unusable;
* `UsesAt tapp c w`: `w` applies `Var (c + #term binders on the path)`; `BadIn tapp g u`: `u` has
  an unusable binder `Abs A w` with `UsesAt tapp 0 w`; `BadIn` makes `getTyp` fail
  (`getTyp_none_of_badIn`) and survives any later `subst` (`BadIn.subst`);
* `BodyUse` / `ArgUse` describe the stepped body and argument, `ArgUse` tracking how many times the
  copy has been shifted (`ArgUse.shift`, `ArgUse.shiftTyp`); `badIn_subst_body` puts them together.
-/

namespace SystemF.Claims.shift_abs_no_incr.BS
open SystemF Typ Term Env
open SystemF.Sb_shift_abs_no_incr (subst shift pstep fromMaybe)
open SystemF.Impl (tshift shiftTyp getBound getVar getTyp promoteTVar)

/-! ## Bound chains -/

/-- Following the bounds `g` of type variables from `S` ends at the non-variable type `R`. -/
inductive Chain (g : Nat → Option Typ) : Typ → Typ → Prop where
  | tvar {x : Nat} {U R : Typ} : g x = some U → Chain g U R → Chain g (TVar x) R
  | other {S : Typ} : (∀ x, S ≠ TVar x) → Chain g S S

theorem Chain.det {g : Nat → Option Typ} {S R1 R2 : Typ} (h1 : Chain g S R1)
    (h2 : Chain g S R2) : R1 = R2 := by
  induction h1 generalizing R2 with
  | tvar hx _ ih =>
    cases h2 with
    | tvar hx' h' => rw [hx] at hx'; cases hx'; exact ih h'
    | other hS => exact absurd rfl (hS _)
  | other hS =>
    cases h2 with
    | tvar _ _ => exact absurd rfl (hS _)
    | other _ => rfl

theorem chain_of_promote {e : Env} {S R : Typ} (h : Lib.Promote e S R) : Chain (getBound e) S R := by
  induction h with
  | tvar hb _ ih => exact Chain.tvar hb ih
  | other hS _ _ => exact Chain.other hS

theorem chain_of_promoteTVar {n : Nat} {e : Env} {S R : Typ} (h : promoteTVar n e S = some R) :
    Chain (getBound e) S R :=
  chain_of_promote (Lib.promote_of_promoteTVar h)

/-- A type that can be applied to a term (`tapp = false`) or to a type (`tapp = true`). -/
def usable (tapp : Bool) : Typ → Bool
  | Arr _ _ => !tapp
  | All _ _ => tapp
  | _ => false

theorem usable_tshift (tapp : Bool) (k : Nat) (T : Typ) : usable tapp (tshift k T) = usable tapp T := by
  cases T with
  | TVar y => rw [Lib.tshift_tvar]; split <;> rfl
  | _ => rfl

/-- Every chain end of `A` under the bounds `g` is unusable. -/
def NoUsable (tapp : Bool) (g : Nat → Option Typ) (A : Typ) : Prop :=
  ∀ R, Chain g A R → usable tapp R = false

/-- The bounds after one more type binding (`getBound (EBound e B)`, `getBound_ebound`). -/
def bshift (g : Nat → Option Typ) (B : Typ) : Nat → Option Typ
  | 0 => some (tshift 0 B)
  | x + 1 => (g x).map (tshift 0)

theorem getBound_ebound (e : Env) (B : Typ) : getBound (EBound e B) = bshift (getBound e) B := by
  funext x
  cases x with
  | zero => rfl
  | succ x => exact Lib.getBound_ebound_succ e B x

theorem getBound_evar (e : Env) (B : Typ) : getBound (EVar e B) = getBound e := by
  funext x; rfl

/-- `g'` is `g` with a type binding inserted at index `k`. -/
def Ins (k : Nat) (g g' : Nat → Option Typ) : Prop :=
  ∀ x, g' (if k ≤ x then x + 1 else x) = (g x).map (tshift k)

theorem Ins.zero (g : Nat → Option Typ) (B : Typ) : Ins 0 g (bshift g B) := by
  intro x
  simp only [Nat.zero_le, ite_true, bshift]

theorem Ins.lift {k : Nat} {g g' : Nat → Option Typ} (hi : Ins k g g') (B : Typ) :
    Ins (k + 1) (bshift g B) (bshift g' (tshift k B)) := by
  intro x
  cases x with
  | zero =>
    simp only [Nat.le_zero, Nat.add_one_ne_zero, ite_false, bshift, Option.map_some,
      Lib.tshift_tshift B (Nat.zero_le k)]
  | succ x =>
    have hidx : (if k + 1 ≤ x + 1 then x + 1 + 1 else x + 1) = (if k ≤ x then x + 1 else x) + 1 := by
      by_cases hc : k ≤ x
      · simp only [hc, ite_true, Nat.add_le_add_iff_right]
      · simp only [hc, ite_false, Nat.add_le_add_iff_right]
    rw [hidx]
    simp only [bshift, hi x, Option.map_map]
    congr 1
    funext U
    simp only [Function.comp, Lib.tshift_tshift U (Nat.zero_le k)]

/-- A chain from a shifted type is the shift of a chain. -/
theorem Chain.unshift {k : Nat} {g g' : Nat → Option Typ} (hi : Ins k g g') {S R : Typ}
    (h : Chain g' S R) : ∀ T, S = tshift k T → ∃ R0, R = tshift k R0 ∧ Chain g T R0 := by
  induction h with
  | @tvar x U R hx _ ih =>
    intro T hT
    cases T with
    | TVar y =>
      have hxy : x = (if k ≤ y then y + 1 else y) := by
        rw [Lib.tshift_tvar] at hT
        by_cases hc : k ≤ y <;> simp only [hc, ite_true, ite_false, Typ.TVar.injEq] at hT ⊢ <;>
          exact hT
      have hg := hi y
      rw [← hxy, hx] at hg
      cases hgy : g y with
      | none => rw [hgy] at hg; simp at hg
      | some U0 =>
        rw [hgy] at hg
        simp only [Option.map_some, Option.some.injEq] at hg
        obtain ⟨R0, hR, h0⟩ := ih U0 hg
        exact ⟨R0, hR, Chain.tvar hgy h0⟩
    | Top => simp [tshift] at hT
    | Arr _ _ => simp [tshift] at hT
    | All _ _ => simp [tshift] at hT
  | @other S hS =>
    intro T hT
    refine ⟨T, hT, Chain.other ?_⟩
    intro x hx
    subst hx
    rw [Lib.tshift_tvar] at hT
    split at hT <;> exact hS _ hT

theorem NoUsable.tshift {tapp : Bool} {k : Nat} {g g' : Nat → Option Typ} (hi : Ins k g g')
    {A : Typ} (h : NoUsable tapp g A) : NoUsable tapp g' (tshift k A) := by
  intro R hR
  obtain ⟨R0, rfl, h0⟩ := Chain.unshift hi hR A rfl
  rw [usable_tshift]
  exact h R0 h0

theorem noUsable_of_unusableAs {tapp : Bool} {e : Env} {ty : Typ}
    (h : unusableAs tapp e ty = true) : NoUsable tapp (getBound e) ty := by
  unfold unusableAs at h
  rw [Bridge.promoteTVar_eq] at h
  intro R hR
  cases hp : promoteTVar 40 e ty with
  | none => rw [hp] at h; simp at h
  | some R' =>
    rw [hp] at h
    have := (chain_of_promoteTVar hp).det hR
    subst this
    cases R' <;> simp_all [usable]

/-! ## The reduct: an unusable binder whose variable is applied -/

/-- `w` applies (`tapp = false`) or instantiates (`tapp = true`) the variable bound `c` term binders
above it, on a path the type checker must type. -/
inductive UsesAt (tapp : Bool) : Nat → Term → Prop where
  | useApp {c : Nat} {a : Term} : tapp = false → UsesAt tapp c (App (Var c) a)
  | useTApp {c : Nat} {T : Typ} : tapp = true → UsesAt tapp c (TApp (Var c) T)
  | abs {c : Nat} {B : Typ} {w : Term} : UsesAt tapp (c + 1) w → UsesAt tapp c (Abs B w)
  | tabs {c : Nat} {B : Typ} {w : Term} : UsesAt tapp c w → UsesAt tapp c (TAbs B w)
  | appL {c : Nat} {f a : Term} : UsesAt tapp c f → UsesAt tapp c (App f a)
  | appR {c : Nat} {f a : Term} : UsesAt tapp c a → UsesAt tapp c (App f a)
  | tappF {c : Nat} {f : Term} {T : Typ} : UsesAt tapp c f → UsesAt tapp c (TApp f T)

/-- `u` (under the bounds `g`) has, on a path the type checker must type, a term binder whose
annotation is unusable and whose variable is applied (`UsesAt tapp 0`). -/
inductive BadIn (tapp : Bool) : (Nat → Option Typ) → Term → Prop where
  | binder {g : Nat → Option Typ} {A : Typ} {w : Term} :
      NoUsable tapp g A → UsesAt tapp 0 w → BadIn tapp g (Abs A w)
  | abs {g : Nat → Option Typ} {B : Typ} {w : Term} : BadIn tapp g w → BadIn tapp g (Abs B w)
  | tabs {g : Nat → Option Typ} {B : Typ} {w : Term} :
      BadIn tapp (bshift g B) w → BadIn tapp g (TAbs B w)
  | appL {g : Nat → Option Typ} {f a : Term} : BadIn tapp g f → BadIn tapp g (App f a)
  | appR {g : Nat → Option Typ} {f a : Term} : BadIn tapp g a → BadIn tapp g (App f a)
  | tappF {g : Nat → Option Typ} {f : Term} {T : Typ} : BadIn tapp g f → BadIn tapp g (TApp f T)

/-! ### `getTyp` fails on such a term -/

theorem getTyp_abs_none {n : Nat} {e : Env} {B : Typ} {w : Term}
    (h : getTyp n (EVar e B) w = none) : getTyp n e (Abs B w) = none := by
  simp only [getTyp, h]

theorem getTyp_tabs_none {n : Nat} {e : Env} {B : Typ} {w : Term}
    (h : getTyp n (EBound e B) w = none) : getTyp n e (TAbs B w) = none := by
  simp only [getTyp, h]

theorem getTyp_appL_none {n : Nat} {e : Env} {f a : Term} (h : getTyp n e f = none) :
    getTyp n e (App f a) = none := by
  simp only [getTyp, h]

theorem getTyp_appR_none {n : Nat} {e : Env} {f a : Term} (h : getTyp n e a = none) :
    getTyp n e (App f a) = none := by
  simp only [getTyp, h]
  split
  · rfl
  · split <;> rfl

theorem getTyp_tappF_none {n : Nat} {e : Env} {f : Term} {T : Typ} (h : getTyp n e f = none) :
    getTyp n e (TApp f T) = none := by
  simp only [getTyp, h]

theorem getTyp_none_of_usesAt {tapp : Bool} {n c : Nat} {w : Term} (h : UsesAt tapp c w) :
    ∀ {e : Env}, (∀ T, getVar e c = some T → NoUsable tapp (getBound e) T) →
      getTyp n e w = none := by
  induction h with
  | @useApp c a ht =>
    intro e he
    simp only [getTyp]
    split
    · rfl
    · rename_i T hT
      have hT' : getVar e c = some T := by
        split at hT
        · exact hT
        · simp at hT
      split
      · rename_i A B hp
        have := he T hT' _ (chain_of_promoteTVar hp)
        simp [usable, ht] at this
      · rfl
  | @useTApp c T ht =>
    intro e he
    simp only [getTyp]
    split
    · rename_i T1 hT
      have hT' : getVar e c = some T1 := by
        split at hT
        · exact hT
        · simp at hT
      split
      · rename_i A B hp
        have := he T1 hT' _ (chain_of_promoteTVar hp)
        simp [usable, ht] at this
      · rfl
    · rfl
  | abs _ ih =>
    intro e he
    apply getTyp_abs_none
    apply ih
    intro T hT
    rw [getBound_evar]
    exact he T hT
  | @tabs c B w _ ih =>
    intro e he
    apply getTyp_tabs_none
    apply ih
    intro T hT
    rw [Lib.getVar_ebound, Option.map_eq_some_iff] at hT
    obtain ⟨T0, hT0, rfl⟩ := hT
    rw [getBound_ebound]
    exact NoUsable.tshift (Ins.zero _ B) (he T0 hT0)
  | appL _ ih => intro e he; exact getTyp_appL_none (ih he)
  | appR _ ih => intro e he; exact getTyp_appR_none (ih he)
  | tappF _ ih => intro e he; exact getTyp_tappF_none (ih he)

theorem getTyp_none_of_badIn {tapp : Bool} {n : Nat} {g : Nat → Option Typ} {u : Term}
    (h : BadIn tapp g u) : ∀ {e : Env}, g = getBound e → getTyp n e u = none := by
  induction h with
  | @binder g A w hA hu =>
    intro e hg
    apply getTyp_abs_none
    apply getTyp_none_of_usesAt hu
    intro T hT
    simp only [Lib.getVar_evar_zero, Option.some.injEq] at hT
    subst hT hg
    rw [getBound_evar]
    exact hA
  | abs _ ih =>
    intro e hg
    exact getTyp_abs_none (ih (by rw [getBound_evar]; exact hg))
  | @tabs g B w _ ih =>
    intro e hg
    exact getTyp_tabs_none (ih (by rw [getBound_ebound, hg]))
  | appL _ ih => intro e hg; exact getTyp_appL_none (ih hg)
  | appR _ ih => intro e hg; exact getTyp_appR_none (ih hg)
  | tappF _ ih => intro e hg; exact getTyp_tappF_none (ih hg)

/-! ### Later substitutions keep it -/

theorem UsesAt.of_subst {tapp : Bool} {c : Nat} {w : Term} (h : UsesAt tapp c w) :
    ∀ {x : Nat} {s : Term}, c < x → UsesAt tapp c (subst w x s) := by
  induction h with
  | useApp ht =>
    intro x s hc
    simp only [subst, hc, ite_true]
    exact UsesAt.useApp ht
  | useTApp ht =>
    intro x s hc
    simp only [subst, hc, ite_true]
    exact UsesAt.useTApp ht
  | abs _ ih =>
    intro x s hc
    simp only [subst]
    exact UsesAt.abs (ih (by omega))
  | tabs _ ih => intro x s hc; simp only [subst]; exact UsesAt.tabs (ih hc)
  | appL _ ih => intro x s hc; simp only [subst]; exact UsesAt.appL (ih hc)
  | appR _ ih => intro x s hc; simp only [subst]; exact UsesAt.appR (ih hc)
  | tappF _ ih => intro x s hc; simp only [subst]; exact UsesAt.tappF (ih hc)

theorem BadIn.of_subst {tapp : Bool} {g : Nat → Option Typ} {u : Term} (h : BadIn tapp g u) :
    ∀ {x : Nat} {s : Term}, BadIn tapp g (subst u x s) := by
  induction h with
  | binder hA hu =>
    intro x s
    simp only [Sb_shift_abs_no_incr.subst]
    exact BadIn.binder hA (hu.of_subst (by omega))
  | abs _ ih => intro x s; simp only [Sb_shift_abs_no_incr.subst]; exact BadIn.abs ih
  | tabs _ ih => intro x s; simp only [Sb_shift_abs_no_incr.subst]; exact BadIn.tabs ih
  | appL _ ih => intro x s; simp only [Sb_shift_abs_no_incr.subst]; exact BadIn.appL ih
  | appR _ ih => intro x s; simp only [Sb_shift_abs_no_incr.subst]; exact BadIn.appR ih
  | tappF _ ih => intro x s; simp only [Sb_shift_abs_no_incr.subst]; exact BadIn.tappF ih

/-! ## The argument copy -/

/-- The flags of the term binders above, innermost first, after one more binder. -/
def consOk (P : Prop) (ok : Nat → Prop) : Nat → Prop
  | 0 => P
  | i + 1 => ok i

/-- `s` is a copy of the λ-redex argument shifted `k` times by the buggy `shift`, under the
bounds `g`: on a path the type checker must type it has `App (Var (y + k)) _` (`tapp = false`) or
`TApp (Var (y + k)) _` (`tapp = true`), where `Var y` was bound by the `y`-th of the `n` term
binders of the copy above the occurrence (their unusability flags `ok`, innermost first) and every
one of those binders outside the `y`-th is unusable. -/
inductive ArgUse (tapp : Bool) : (Nat → Option Typ) → Nat → Nat → (Nat → Prop) → Term → Prop where
  | useApp {g : Nat → Option Typ} {k n : Nat} {ok : Nat → Prop} {y : Nat} {a : Term} :
      tapp = false → y < n → (∀ i, y < i → i < n → ok i) → ArgUse tapp g k n ok (App (Var (y + k)) a)
  | useTApp {g : Nat → Option Typ} {k n : Nat} {ok : Nat → Prop} {y : Nat} {T : Typ} :
      tapp = true → y < n → (∀ i, y < i → i < n → ok i) →
      ArgUse tapp g k n ok (TApp (Var (y + k)) T)
  | abs {g : Nat → Option Typ} {k n : Nat} {ok : Nat → Prop} {B : Typ} {w : Term} :
      ArgUse tapp g k (n + 1) (consOk (NoUsable tapp g B) ok) w → ArgUse tapp g k n ok (Abs B w)
  | tabs {g : Nat → Option Typ} {k n : Nat} {ok : Nat → Prop} {B : Typ} {w : Term} :
      ArgUse tapp (bshift g B) k n ok w → ArgUse tapp g k n ok (TAbs B w)
  | appL {g : Nat → Option Typ} {k n : Nat} {ok : Nat → Prop} {f a : Term} :
      ArgUse tapp g k n ok f → ArgUse tapp g k n ok (App f a)
  | appR {g : Nat → Option Typ} {k n : Nat} {ok : Nat → Prop} {f a : Term} :
      ArgUse tapp g k n ok a → ArgUse tapp g k n ok (App f a)
  | tappF {g : Nat → Option Typ} {k n : Nat} {ok : Nat → Prop} {f : Term} {T : Typ} :
      ArgUse tapp g k n ok f → ArgUse tapp g k n ok (TApp f T)

/-- The buggy `shift 0` increments every variable, the argument's own bound ones included. -/
theorem ArgUse.of_shift {tapp : Bool} {g : Nat → Option Typ} {k n : Nat} {ok : Nat → Prop} {s : Term}
    (h : ArgUse tapp g k n ok s) : ArgUse tapp g (k + 1) n ok (shift 0 s) := by
  induction h with
  | @useApp g k n ok y a ht hy hok =>
    have : shift 0 (App (Var (y + k)) a) = App (Var (y + (k + 1))) (shift 0 a) := by
      simp only [Sb_shift_abs_no_incr.shift, Int.toNat_zero, Nat.zero_le, ite_true]
      congr 2; omega
    rw [this]; exact ArgUse.useApp ht hy hok
  | @useTApp g k n ok y T ht hy hok =>
    have : shift 0 (TApp (Var (y + k)) T) = TApp (Var (y + (k + 1))) T := by
      simp only [Sb_shift_abs_no_incr.shift, Int.toNat_zero, Nat.zero_le, ite_true]
      congr 2; omega
    rw [this]; exact ArgUse.useTApp ht hy hok
  | abs _ ih => simp only [Sb_shift_abs_no_incr.shift]; exact ArgUse.abs ih
  | tabs _ ih => simp only [Sb_shift_abs_no_incr.shift]; exact ArgUse.tabs ih
  | appL _ ih => simp only [Sb_shift_abs_no_incr.shift]; exact ArgUse.appL ih
  | appR _ ih => simp only [Sb_shift_abs_no_incr.shift]; exact ArgUse.appR ih
  | tappF _ ih => simp only [Sb_shift_abs_no_incr.shift]; exact ArgUse.tappF ih

/-- `shiftTyp m` (a type binding inserted at index `m`) keeps the copy's shape, and unusable
annotations stay unusable. -/
theorem ArgUse.of_shiftTyp {tapp : Bool} {g : Nat → Option Typ} {k n : Nat} {ok : Nat → Prop}
    {s : Term} (h : ArgUse tapp g k n ok s) :
    ∀ {m : Nat} {g' : Nat → Option Typ} {ok' : Nat → Prop}, Ins m g g' → (∀ i, ok i → ok' i) →
      ArgUse tapp g' k n ok' (shiftTyp m s) := by
  induction h with
  | useApp ht hy hok =>
    intro m g' ok' _ hok'
    exact ArgUse.useApp ht hy (fun i h1 h2 => hok' i (hok i h1 h2))
  | useTApp ht hy hok =>
    intro m g' ok' _ hok'
    exact ArgUse.useTApp ht hy (fun i h1 h2 => hok' i (hok i h1 h2))
  | @abs g k n ok B w _ ih =>
    intro m g' ok' hi hok'
    rw [Lib.shiftTyp_abs]
    apply ArgUse.abs
    apply ih hi
    intro i hi'
    cases i with
    | zero => exact NoUsable.tshift hi hi'
    | succ i => exact hok' i hi'
  | @tabs g k n ok B w _ ih =>
    intro m g' ok' hi hok'
    rw [Lib.shiftTyp_tabs]
    exact ArgUse.tabs (ih (hi.lift B) hok')
  | appL _ ih => intro m g' ok' hi hok'; exact ArgUse.appL (ih hi hok')
  | appR _ ih => intro m g' ok' hi hok'; exact ArgUse.appR (ih hi hok')
  | tappF _ ih => intro m g' ok' hi hok'; rw [Lib.shiftTyp_tapp]; exact ArgUse.tappF (ih hi hok')

/-- After at least one shift the occurrence is captured: either by an (unusable) binder of the
copy, giving `BadIn`, or by the `j`-th binder above the copy. -/
theorem ArgUse.capture {tapp : Bool} {g : Nat → Option Typ} {k n : Nat} {ok : Nat → Prop}
    {s : Term} (h : ArgUse tapp g k n ok s) (hk : 1 ≤ k) :
    BadIn tapp g s ∨ ∃ j, UsesAt tapp j s ∧ ((j < n ∧ ok j) ∨ (n ≤ j ∧ j < n + k)) := by
  induction h with
  | @useApp g k n ok y a ht hy hok =>
    refine Or.inr ⟨y + k, UsesAt.useApp ht, ?_⟩
    by_cases hc : y + k < n
    · exact Or.inl ⟨hc, hok _ (by omega) hc⟩
    · exact Or.inr ⟨by omega, by omega⟩
  | @useTApp g k n ok y T ht hy hok =>
    refine Or.inr ⟨y + k, UsesAt.useTApp ht, ?_⟩
    by_cases hc : y + k < n
    · exact Or.inl ⟨hc, hok _ (by omega) hc⟩
    · exact Or.inr ⟨by omega, by omega⟩
  | @abs g k n ok B w _ ih =>
    rcases ih hk with hb | ⟨j, hu, hj⟩
    · exact Or.inl (BadIn.abs hb)
    · cases j with
      | zero =>
        rcases hj with ⟨_, hP⟩ | ⟨h1, _⟩
        · exact Or.inl (BadIn.binder hP hu)
        · omega
      | succ j =>
        refine Or.inr ⟨j, UsesAt.abs hu, ?_⟩
        rcases hj with ⟨h1, hP⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by omega, hP⟩
        · exact Or.inr ⟨by omega, by omega⟩
  | tabs _ ih =>
    rcases ih hk with hb | ⟨j, hu, hj⟩
    · exact Or.inl (BadIn.tabs hb)
    · exact Or.inr ⟨j, UsesAt.tabs hu, hj⟩
  | appL _ ih =>
    rcases ih hk with hb | ⟨j, hu, hj⟩
    · exact Or.inl (BadIn.appL hb)
    · exact Or.inr ⟨j, UsesAt.appL hu, hj⟩
  | appR _ ih =>
    rcases ih hk with hb | ⟨j, hu, hj⟩
    · exact Or.inl (BadIn.appR hb)
    · exact Or.inr ⟨j, UsesAt.appR hu, hj⟩
  | tappF _ ih =>
    rcases ih hk with hb | ⟨j, hu, hj⟩
    · exact Or.inl (BadIn.tappF hb)
    · exact Or.inr ⟨j, UsesAt.tappF hu, hj⟩

/-! ## The body -/

/-- The (stepped) body uses the variable `Var c` (`c` the term binders above it in the body, at
least one) on a path the type checker must type, every term binder above it being unusable. -/
inductive BodyUse (tapp : Bool) : (Nat → Option Typ) → Nat → Term → Prop where
  | var {g : Nat → Option Typ} {c : Nat} : 1 ≤ c → BodyUse tapp g c (Var c)
  | abs {g : Nat → Option Typ} {c : Nat} {B : Typ} {w : Term} :
      NoUsable tapp g B → BodyUse tapp g (c + 1) w → BodyUse tapp g c (Abs B w)
  | tabs {g : Nat → Option Typ} {c : Nat} {B : Typ} {w : Term} :
      BodyUse tapp (bshift g B) c w → BodyUse tapp g c (TAbs B w)
  | appL {g : Nat → Option Typ} {c : Nat} {f a : Term} :
      BodyUse tapp g c f → BodyUse tapp g c (App f a)
  | appR {g : Nat → Option Typ} {c : Nat} {f a : Term} :
      BodyUse tapp g c a → BodyUse tapp g c (App f a)
  | tappF {g : Nat → Option Typ} {c : Nat} {f : Term} {T : Typ} :
      BodyUse tapp g c f → BodyUse tapp g c (TApp f T)

theorem BodyUse.of_subst {tapp : Bool} {g : Nat → Option Typ} {c : Nat} {w : Term}
    (h : BodyUse tapp g c w) :
    ∀ {ok : Nat → Prop} {s : Term}, ArgUse tapp g c 0 ok s →
      BadIn tapp g (subst w c s) ∨ ∃ j, j < c ∧ UsesAt tapp j (subst w c s) := by
  induction h with
  | @var g c hc =>
    intro ok s hs
    have : subst (Var c) c s = s := by simp [Sb_shift_abs_no_incr.subst]
    rw [this]
    rcases hs.capture hc with hb | ⟨j, hu, hj⟩
    · exact Or.inl hb
    · right
      refine ⟨j, ?_, hu⟩
      rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
      · omega
      · omega
  | @abs g c B w hB _ ih =>
    intro ok s hs
    have : subst (Abs B w) c s = Abs B (subst w (c + 1) (shift 0 s)) := by
      simp only [Sb_shift_abs_no_incr.subst, Nat.add_comm]
    rw [this]
    rcases ih hs.of_shift with hb | ⟨j, hj, hu⟩
    · exact Or.inl (BadIn.abs hb)
    · cases j with
      | zero => exact Or.inl (BadIn.binder hB hu)
      | succ j => exact Or.inr ⟨j, by omega, UsesAt.abs hu⟩
  | @tabs g c B w _ ih =>
    intro ok s hs
    have : subst (TAbs B w) c s = TAbs B (subst w c (shiftTyp 0 s)) := by
      simp only [Sb_shift_abs_no_incr.subst, Bridge.shiftTyp_eq]
    rw [this]
    rcases ih (hs.of_shiftTyp (Ins.zero g B) (fun _ h => h)) with hb | ⟨j, hj, hu⟩
    · exact Or.inl (BadIn.tabs hb)
    · exact Or.inr ⟨j, hj, UsesAt.tabs hu⟩
  | appL _ ih =>
    intro ok s hs
    simp only [Sb_shift_abs_no_incr.subst]
    rcases ih hs with hb | ⟨j, hj, hu⟩
    · exact Or.inl (BadIn.appL hb)
    · exact Or.inr ⟨j, hj, UsesAt.appL hu⟩
  | appR _ ih =>
    intro ok s hs
    simp only [Sb_shift_abs_no_incr.subst]
    rcases ih hs with hb | ⟨j, hj, hu⟩
    · exact Or.inl (BadIn.appR hb)
    · exact Or.inr ⟨j, hj, UsesAt.appR hu⟩
  | tappF _ ih =>
    intro ok s hs
    simp only [Sb_shift_abs_no_incr.subst]
    rcases ih hs with hb | ⟨j, hj, hu⟩
    · exact Or.inl (BadIn.tappF hb)
    · exact Or.inr ⟨j, hj, UsesAt.tappF hu⟩

theorem badIn_subst_body {tapp : Bool} {g : Nat → Option Typ} {w s : Term} {ok : Nat → Prop}
    (hw : BodyUse tapp g 0 w) (hs : ArgUse tapp g 0 0 ok s) : BadIn tapp g (subst w 0 s) := by
  rcases hw.of_subst hs with hb | ⟨j, hj, _⟩
  · exact hb
  · omega

/-! ## From the input (`member`) to the stepped body and argument -/

/-- The body or argument after `pstep` (unchanged if it does not step). -/
def stepOr (t : Term) : Term := fromMaybe t (pstep t)

theorem stepOr_var (y : Nat) : stepOr (Var y) = Var y := rfl

theorem pstep_abs (B : Typ) (w : Term) : pstep (Abs B w) = (pstep w).map (Abs B) := by
  simp only [Sb_shift_abs_no_incr.pstep]
  cases pstep w <;> rfl

theorem pstep_tabs (B : Typ) (w : Term) : pstep (TAbs B w) = (pstep w).map (TAbs B) := by
  simp only [Sb_shift_abs_no_incr.pstep]
  cases pstep w <;> rfl

theorem stepOr_abs (B : Typ) (w : Term) : stepOr (Abs B w) = Abs B (stepOr w) := by
  simp only [stepOr, pstep_abs]
  cases pstep w <;> rfl

theorem stepOr_tabs (B : Typ) (w : Term) : stepOr (TAbs B w) = TAbs B (stepOr w) := by
  simp only [stepOr, pstep_tabs]
  cases pstep w <;> rfl

theorem pstep_app_beta (B : Typ) (body a : Term) :
    pstep (App (Abs B body) a) = some (subst (stepOr body) 0 (stepOr a)) := rfl

theorem pstep_app {f a : Term} (hf : ∀ B b, f ≠ Abs B b) :
    pstep (App f a) = match pstep f, pstep a with
      | none, none => none
      | mt1, mt2 => some (App (fromMaybe f mt1) (fromMaybe a mt2)) :=
  Sb_shift_abs_no_incr.pstep.eq_3 _ _ (fun B b h => hf B b h)

theorem stepOr_app {f a : Term} (hf : ∀ B b, f ≠ Abs B b) :
    stepOr (App f a) = App (stepOr f) (stepOr a) := by
  simp only [stepOr, pstep_app hf]
  cases pstep f <;> cases pstep a <;> rfl

theorem pstep_app_some {f a : Term} (hf : ∀ B b, f ≠ Abs B b)
    (h : (pstep f).isSome ∨ (pstep a).isSome) :
    pstep (App f a) = some (App (stepOr f) (stepOr a)) := by
  simp only [stepOr, pstep_app hf]
  cases hpf : pstep f <;> cases hpa : pstep a <;> simp_all

theorem pstep_tapp {f : Term} {T : Typ} (hf : ∀ B b, f ≠ TAbs B b) :
    pstep (TApp f T) = (pstep f).map (fun f' => TApp f' T) := by
  rw [Sb_shift_abs_no_incr.pstep.eq_6 _ _ (fun B b h => hf B b h)]
  cases pstep f <;> rfl

theorem stepOr_tapp {f : Term} {T : Typ} (hf : ∀ B b, f ≠ TAbs B b) :
    stepOr (TApp f T) = TApp (stepOr f) T := by
  simp only [stepOr, pstep_tapp hf]
  cases pstep f <;> rfl

theorem bodyUse_of_bodyUseUnderAbs {tapp : Bool} {body : Term} :
    ∀ {e : Env} {c : Nat}, bodyUseUnderAbs tapp e c body = true →
      BodyUse tapp (getBound e) c (stepOr body) := by
  induction body with
  | Var n =>
    intro e c h
    simp only [bodyUseUnderAbs, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, hc⟩ := h
    exact BodyUse.var hc
  | Abs B w ih =>
    intro e c h
    simp only [bodyUseUnderAbs, Bool.and_eq_true] at h
    rw [stepOr_abs]
    have := ih h.2
    rw [getBound_evar] at this
    exact BodyUse.abs (noUsable_of_unusableAs h.1) this
  | App f a ihf iha =>
    intro e c h
    cases f with
    | Abs _ _ => simp [bodyUseUnderAbs] at h
    | Var y =>
      simp only [bodyUseUnderAbs, Bool.or_eq_true] at h
      rw [stepOr_app (by intros; simp)]
      rcases h with h | h
      · exact BodyUse.appL (ihf h)
      · exact BodyUse.appR (iha h)
    | App f1 f2 =>
      simp only [bodyUseUnderAbs, Bool.or_eq_true] at h
      rw [stepOr_app (by intros; simp)]
      rcases h with h | h
      · exact BodyUse.appL (ihf h)
      · exact BodyUse.appR (iha h)
    | TAbs B b =>
      simp only [bodyUseUnderAbs, Bool.or_eq_true] at h
      rw [stepOr_app (by intros; simp)]
      rcases h with h | h
      · exact BodyUse.appL (ihf h)
      · exact BodyUse.appR (iha h)
    | TApp f1 T =>
      simp only [bodyUseUnderAbs, Bool.or_eq_true] at h
      rw [stepOr_app (by intros; simp)]
      rcases h with h | h
      · exact BodyUse.appL (ihf h)
      · exact BodyUse.appR (iha h)
  | TAbs B w ih =>
    intro e c h
    simp only [bodyUseUnderAbs] at h
    rw [stepOr_tabs]
    have := ih h
    rw [getBound_ebound] at this
    exact BodyUse.tabs this
  | TApp f T ih =>
    intro e c h
    cases f with
    | TAbs _ _ => simp [bodyUseUnderAbs] at h
    | _ =>
      simp only [bodyUseUnderAbs] at h
      rw [stepOr_tapp (by intros; simp)]
      exact BodyUse.tappF (ih h)

theorem getElem?_of_all {l : List Bool} (h : l.all id = true) {i : Nat} (hi : i < l.length) :
    l[i]? = some true := by
  induction l generalizing i with
  | nil => simp at hi
  | cons b l ih =>
    simp only [List.all_cons, Bool.and_eq_true, id] at h
    cases i with
    | zero => simp [h.1]
    | succ i => simp only [List.getElem?_cons_succ]; exact ih h.2 (by simp at hi; omega)

theorem getElem?_of_boundWithUnusableOuter {oks : List Bool} {y : Nat}
    (h : boundWithUnusableOuter oks y = true) :
    y < oks.length ∧ ∀ i, y < i → i < oks.length → oks[i]? = some true := by
  simp only [boundWithUnusableOuter, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun i h1 h2 => ?_⟩
  have := getElem?_of_all h.2 (i := i - (y + 1)) (by simp; omega)
  rw [List.getElem?_drop] at this
  rwa [show y + 1 + (i - (y + 1)) = i by omega] at this

theorem argUse_of_argUsesLocal {tapp : Bool} {arg : Term} :
    ∀ {e : Env} {oks : List Bool} {ok : Nat → Prop}, argUsesLocal tapp e oks arg = true →
      (∀ i, oks[i]? = some true → ok i) →
      ArgUse tapp (getBound e) 0 oks.length ok (stepOr arg) := by
  induction arg with
  | Var n => intro e oks ok h; simp [argUsesLocal] at h
  | Abs B w ih =>
    intro e oks ok h hok
    simp only [argUsesLocal] at h
    rw [stepOr_abs]
    apply ArgUse.abs
    have := ih (ok := consOk (NoUsable tapp (getBound e) B) ok) h ?_
    · rw [getBound_evar] at this
      simpa using this
    · intro i hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        exact noUsable_of_unusableAs hi
      | succ i => exact hok i (by simpa using hi)
  | App f a ihf iha =>
    intro e oks ok h hok
    cases f with
    | Abs _ _ => simp [argUsesLocal] at h
    | Var y =>
      simp only [argUsesLocal, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
      rw [stepOr_app (by intros; simp), stepOr_var]
      rcases h with ⟨ht, hb⟩ | h
      · obtain ⟨hy, hi⟩ := getElem?_of_boundWithUnusableOuter hb
        exact ArgUse.useApp (y := y) ht hy (fun i h1 h2 => hok i (hi i h1 h2))
      · exact ArgUse.appR (iha h hok)
    | App f1 f2 =>
      simp only [argUsesLocal, Bool.or_eq_true] at h
      rw [stepOr_app (by intros; simp)]
      rcases h with h | h
      · exact ArgUse.appL (ihf h hok)
      · exact ArgUse.appR (iha h hok)
    | TAbs B b =>
      simp only [argUsesLocal, Bool.or_eq_true] at h
      rw [stepOr_app (by intros; simp)]
      rcases h with h | h
      · exact ArgUse.appL (ihf h hok)
      · exact ArgUse.appR (iha h hok)
    | TApp f1 T =>
      simp only [argUsesLocal, Bool.or_eq_true] at h
      rw [stepOr_app (by intros; simp)]
      rcases h with h | h
      · exact ArgUse.appL (ihf h hok)
      · exact ArgUse.appR (iha h hok)
  | TAbs B w ih =>
    intro e oks ok h hok
    simp only [argUsesLocal] at h
    rw [stepOr_tabs]
    have := ih h hok
    rw [getBound_ebound] at this
    exact ArgUse.tabs this
  | TApp f T ih =>
    intro e oks ok h hok
    cases f with
    | TAbs _ _ => simp [argUsesLocal] at h
    | Var y =>
      simp only [argUsesLocal, Bool.and_eq_true] at h
      have : stepOr (TApp (Var y) T) = TApp (Var y) T := rfl
      rw [this]
      obtain ⟨hy, hi⟩ := getElem?_of_boundWithUnusableOuter h.2
      exact ArgUse.useTApp (y := y) h.1 hy (fun i h1 h2 => hok i (hi i h1 h2))
    | Abs B b =>
      simp only [argUsesLocal] at h
      rw [stepOr_tapp (by intros; simp)]
      exact ArgUse.tappF (ih h hok)
    | App f1 f2 =>
      simp only [argUsesLocal] at h
      rw [stepOr_tapp (by intros; simp)]
      exact ArgUse.tappF (ih h hok)
    | TApp f1 T1 =>
      simp only [argUsesLocal] at h
      rw [stepOr_tapp (by intros; simp)]
      exact ArgUse.tappF (ih h hok)

/-- A capturing redex steps to a term with an applied variable captured by an unusable binder. -/
theorem badIn_of_capturingRedex {e : Env} {ty : Typ} {body arg : Term}
    (h : capturingRedex e ty body arg = true) :
    ∃ tapp, BadIn tapp (getBound e) (subst (stepOr body) 0 (stepOr arg)) := by
  simp only [capturingRedex, Bool.or_eq_true, Bool.and_eq_true] at h
  have key : ∀ tapp, bodyUseUnderAbs tapp (EVar e ty) 0 body = true →
      argUsesLocal tapp e [] arg = true →
      BadIn tapp (getBound e) (subst (stepOr body) 0 (stepOr arg)) := by
    intro tapp hb ha
    have hw := bodyUse_of_bodyUseUnderAbs hb
    rw [getBound_evar] at hw
    have hs := argUse_of_argUsesLocal (ok := fun _ => True) ha (fun _ _ => trivial)
    exact badIn_subst_body hw hs
  rcases h with ⟨hb, ha⟩ | ⟨hb, ha⟩
  · exact ⟨false, key false hb ha⟩
  · exact ⟨true, key true hb ha⟩

/-- The whole reduct keeps the captured application on a typed path. -/
theorem badIn_of_hasCapturingRedex : ∀ (e : Env) (t : Term), hasCapturingRedex e t = true →
    ∃ t', pstep t = some t' ∧ ∃ tapp, BadIn tapp (getBound e) t'
  | _, Var _, h => by simp [hasCapturingRedex] at h
  | e, Abs B w, h => by
    simp only [hasCapturingRedex] at h
    obtain ⟨w', hw', tapp, hb⟩ := badIn_of_hasCapturingRedex (EVar e B) w h
    rw [getBound_evar] at hb
    exact ⟨Abs B w', by rw [pstep_abs, hw']; rfl, tapp, BadIn.abs hb⟩
  | e, App (Abs B body) a, h => by
    simp only [hasCapturingRedex, Bool.or_eq_true] at h
    refine ⟨_, pstep_app_beta B body a, ?_⟩
    rcases h with h | h
    · exact badIn_of_capturingRedex h
    · obtain ⟨b', hb', tapp, hb⟩ := badIn_of_hasCapturingRedex (EVar e B) body h
      rw [getBound_evar] at hb
      have : stepOr body = b' := by simp only [stepOr, hb']; rfl
      rw [this]
      exact ⟨tapp, hb.of_subst⟩
  | e, App (Var y) a, h => by
    simp only [hasCapturingRedex, Bool.false_or] at h
    obtain ⟨a', ha', tapp, hb⟩ := badIn_of_hasCapturingRedex e a h
    refine ⟨_, pstep_app_some (by intros; simp) (Or.inr (by simp [ha'])), tapp, ?_⟩
    have : stepOr a = a' := by simp only [stepOr, ha']; rfl
    rw [this]; exact BadIn.appR hb
  | e, App (App f1 f2) a, h => by
    simp only [hasCapturingRedex, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨f', hf', tapp, hb⟩ := badIn_of_hasCapturingRedex e (App f1 f2) h
      refine ⟨_, pstep_app_some (by intros; simp) (Or.inl (by simp [hf'])), tapp, ?_⟩
      have : stepOr (App f1 f2) = f' := by simp only [stepOr, hf']; rfl
      rw [this]; exact BadIn.appL hb
    · obtain ⟨a', ha', tapp, hb⟩ := badIn_of_hasCapturingRedex e a h
      refine ⟨_, pstep_app_some (by intros; simp) (Or.inr (by simp [ha'])), tapp, ?_⟩
      have : stepOr a = a' := by simp only [stepOr, ha']; rfl
      rw [this]; exact BadIn.appR hb
  | e, App (TAbs B b) a, h => by
    simp only [hasCapturingRedex, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨f', hf', tapp, hb⟩ := badIn_of_hasCapturingRedex e (TAbs B b) h
      refine ⟨_, pstep_app_some (by intros; simp) (Or.inl (by simp [hf'])), tapp, ?_⟩
      have : stepOr (TAbs B b) = f' := by simp only [stepOr, hf']; rfl
      rw [this]; exact BadIn.appL hb
    · obtain ⟨a', ha', tapp, hb⟩ := badIn_of_hasCapturingRedex e a h
      refine ⟨_, pstep_app_some (by intros; simp) (Or.inr (by simp [ha'])), tapp, ?_⟩
      have : stepOr a = a' := by simp only [stepOr, ha']; rfl
      rw [this]; exact BadIn.appR hb
  | e, App (TApp f1 T) a, h => by
    simp only [hasCapturingRedex, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨f', hf', tapp, hb⟩ := badIn_of_hasCapturingRedex e (TApp f1 T) h
      refine ⟨_, pstep_app_some (by intros; simp) (Or.inl (by simp [hf'])), tapp, ?_⟩
      have : stepOr (TApp f1 T) = f' := by simp only [stepOr, hf']; rfl
      rw [this]; exact BadIn.appL hb
    · obtain ⟨a', ha', tapp, hb⟩ := badIn_of_hasCapturingRedex e a h
      refine ⟨_, pstep_app_some (by intros; simp) (Or.inr (by simp [ha'])), tapp, ?_⟩
      have : stepOr a = a' := by simp only [stepOr, ha']; rfl
      rw [this]; exact BadIn.appR hb
  | e, TAbs B w, h => by
    simp only [hasCapturingRedex] at h
    obtain ⟨w', hw', tapp, hb⟩ := badIn_of_hasCapturingRedex (EBound e B) w h
    rw [getBound_ebound] at hb
    exact ⟨TAbs B w', by rw [pstep_tabs, hw']; rfl, tapp, BadIn.tabs hb⟩
  | _, TApp (TAbs _ _) _, h => by simp [hasCapturingRedex] at h
  | e, TApp (Var y) T, h => by simp [hasCapturingRedex] at h
  | e, TApp (Abs B b) T, h => by
    simp only [hasCapturingRedex] at h
    obtain ⟨f', hf', tapp, hb⟩ := badIn_of_hasCapturingRedex e (Abs B b) h
    exact ⟨_, by rw [pstep_tapp (by intros; simp), hf']; rfl, tapp, BadIn.tappF hb⟩
  | e, TApp (App f1 f2) T, h => by
    simp only [hasCapturingRedex] at h
    obtain ⟨f', hf', tapp, hb⟩ := badIn_of_hasCapturingRedex e (App f1 f2) h
    exact ⟨_, by rw [pstep_tapp (by intros; simp), hf']; rfl, tapp, BadIn.tappF hb⟩
  | e, TApp (TApp f1 T1) T, h => by
    simp only [hasCapturingRedex] at h
    obtain ⟨f', hf', tapp, hb⟩ := badIn_of_hasCapturingRedex e (TApp f1 T1) h
    exact ⟨_, by rw [pstep_tapp (by intros; simp), hf']; rfl, tapp, BadIn.tappF hb⟩

/-- **Bug soundness.** Every valid member of b fails P on the buggy code. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  obtain ⟨t', hst, tapp, hbad⟩ := badIn_of_hasCapturingRedex .Empty x.t hm
  have hnone : getTyp 1000 .Empty t' = none := getTyp_none_of_badIn hbad rfl
  obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hv
  intro hP
  apply hP
  simp only [SpecSb_shift_abs_no_incr.prop_SinglePreserve, hty, hst,
    SpecLibSb_shift_abs_no_incr.mtypeCheck, Bridge.typeCheck_eq, Impl.typeCheck, hnone]

end SystemF.Claims.shift_abs_no_incr.BS
