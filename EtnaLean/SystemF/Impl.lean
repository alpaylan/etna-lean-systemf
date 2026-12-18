import EtnaLean.SystemF.Base
/-!
# ETNA System F: the implementation, with its mutants

A line-by-line port of `etna-rocq-systemf/Src/Impl.v` (`workloads/Coq/SystemF/Src/Impl.v` of
github.com/jwshii/etna), with all 18 of its mutants (`tshift_*`, `shift_*`, `tsubst_*`, `subst_*`),
and one difference: `getBound` shifts the bound it returns, as ETNA's Haskell FSUB and Racket
workloads do, and Rocq's unshifted `getBound` is a 19th mutant, `get_bound_no_shift` (see
`getBound`).
`shift`'s cutoff is an `Int`, as Coq's `Z`, and `Int.toNat` matches Coq's `Z.to_nat` (negative
integers saturate to `0`).

As in Rocq, the type checker (`getVar`, `promoteTVar`, `subCheck`, `getTyp`, `typeCheck`) is part
of the implementation: it calls `tshift` and `tsubst`, so it runs the active (possibly mutated)
code too.

Mutants are marauders variations (github.com/alpaylan/marauders, Lean syntax; markers are
comments with the `|` marker). The correct code is active; `marauders set <mutant>` activates a
mutant in place and `marauders reset` restores the correct code.
-/

namespace SystemF.Impl
open SystemF Typ Term Env Ctx

/-! ## Shifting and substitution -/

def tshift (x : Nat) (typ : Typ) : Typ :=
  match typ with
  | Top => Top
  | TVar y =>
    /-| tshift_tvar -/
    if x ≤ y then TVar (1 + y)
    else TVar y
    /-|| tshift_tvar_all -/
    /-|
    TVar (1 + y)
    -/
    /-|| tshift_tvar_no_incr -/
    /-|
    TVar y
    -/
    /- |-/
  | Arr ty1 ty2 => Arr (tshift x ty1) (tshift x ty2)
  | All ty1 ty2 =>
    /-| tshift_all -/
    All (tshift x ty1) (tshift (1 + x) ty2)
    /-|| tshift_all_no_incr -/
    /-|
    All (tshift x ty1) (tshift x ty2)
    -/
    /- |-/

def shift (x : Int) (t : Term) : Term :=
  match t with
  | Var y =>
    /-| shift_var -/
    if x.toNat ≤ y then Var (1 + y) else Var y
    /-|| shift_var_all -/
    /-|
    Var (1 + y)
    -/
    /-|| shift_var_no_incr -/
    /-|
    Var y
    -/
    /- |-/
  | Abs ty1 t2 =>
    /-| shift_abs -/
    Abs ty1 (shift ((1 + x.toNat : Nat) : Int) t2)
    /-|| shift_abs_no_incr -/
    /-|
    Abs ty1 (shift x t2)
    -/
    /- |-/
  | App t1 t2 => App (shift x t1) (shift x t2)
  | TAbs ty1 t2 => TAbs ty1 (shift x t2)
  | TApp t1 ty2 => TApp (shift x t1) ty2

def shiftTyp (x : Nat) (t : Term) : Term :=
  match t with
  | Var y => Var y
  | Abs ty1 t2 => Abs (tshift x ty1) (shiftTyp x t2)
  | App t1 t2 => App (shiftTyp x t1) (shiftTyp x t2)
  | TAbs ty1 t2 =>
    /-| shift_typ_tabs -/
    TAbs (tshift x ty1) (shiftTyp (1 + x) t2)
    /-|| shift_typ_tabs_no_incr -/
    /-|
    TAbs (tshift x ty1) (shiftTyp x t2)
    -/
    /- |-/
  | TApp t1 ty2 => TApp (shiftTyp x t1) (tshift x ty2)

def tsubst (ty : Typ) (x : Nat) (ty' : Typ) : Typ :=
  match ty with
  | Top => Top
  | TVar y =>
    /-| tsubst_tvar -/
    if y < x then TVar y
    else if y = x then ty' else TVar (y - 1)
    /-|| tsubst_tvar_flip -/
    /-|
    if y < x then TVar (y - 1)
    else if y = x then ty' else TVar y
    -/
    /-|| tsubst_tvar_no_shift -/
    /-|
    if y < x then TVar y
    else if y = x then ty' else TVar y
    -/
    /-|| tsubst_tvar_over_shift -/
    /-|
    if y < x then TVar (y - 1)
    else if y = x then ty' else TVar (y - 1)
    -/
    /- |-/
  | Arr ty1 ty2 => Arr (tsubst ty1 x ty') (tsubst ty2 x ty')
  | All ty1 ty2 =>
    /-| tsubst_all -/
    All (tsubst ty1 x ty') (tsubst ty2 (1 + x) (tshift 0 ty'))
    /-|| tsubst_all_no_tshift -/
    /-|
    All (tsubst ty1 x ty') (tsubst ty2 (1 + x) ty')
    -/
    /- |-/

def subst (t : Term) (x : Nat) (t' : Term) : Term :=
  match t with
  | Var y =>
    /-| subst_var -/
    if y < x then Var y
    else if y = x then t' else Var (y - 1)
    /-|| subst_var_flip -/
    /-|
    if y < x then Var (y - 1)
    else if y = x then t' else Var y
    -/
    /-|| subst_var_no_decr -/
    /-|
    if y < x then Var y
    else if y = x then t' else Var y
    -/
    /- |-/
  | Abs ty1 t2 =>
    /-| subst_abs -/
    Abs ty1 (subst t2 (1 + x) (shift 0 t'))
    /-|| subst_abs_no_shift -/
    /-|
    Abs ty1 (subst t2 (1 + x) t')
    -/
    /-|| subst_abs_no_incr -/
    /-|
    Abs ty1 (subst t2 x (shift 0 t'))
    -/
    /- |-/
  | App t1 t2 => App (subst t1 x t') (subst t2 x t')
  | TAbs ty1 t2 =>
    /-| subst_tabs -/
    TAbs ty1 (subst t2 x (shiftTyp 0 t'))
    /-|| subst_tabs_no_shift -/
    /-|
    TAbs ty1 (subst t2 x t')
    -/
    /- |-/
  | TApp t1 ty2 => TApp (subst t1 x t') ty2

def substTyp (t : Term) (x : Nat) (ty : Typ) : Term :=
  match t with
  | Var y => Var y
  | Abs ty1 t2 => Abs (tsubst ty1 x ty) (substTyp t2 x ty)
  | App t1 t2 => App (substTyp t1 x ty) (substTyp t2 x ty)
  | TAbs ty1 t2 =>
    /-| subst_typ_tabs -/
    TAbs (tsubst ty1 x ty) (substTyp t2 (1 + x) (tshift 0 ty))
    /-|| subst_typ_tabs_no_incr -/
    /-|
    TAbs (tsubst ty1 x ty) (substTyp t2 x (tshift 0 ty))
    -/
    /-|| subst_typ_tabs_no_shift -/
    /-|
    TAbs (tsubst ty1 x ty) (substTyp t2 (1 + x) ty)
    -/
    /- |-/
  | TApp t1 ty2 => TApp (substTyp t1 x ty) (tsubst ty2 x ty)

/-! ## Stepping -/

def fromMaybe {α : Type} (a : α) : Option α → α
  | some v => v
  | none => a

/-- One step of parallel reduction (`none`: nothing to reduce). -/
def pstep : Term → Option Term
  | Abs ty t => do
    let t' ← pstep t
    some (Abs ty t')
  | App (Abs _ t1) t2 =>
    let t1' := fromMaybe t1 (pstep t1)
    let t2' := fromMaybe t2 (pstep t2)
    some (subst t1' 0 t2')
  | App t1 t2 =>
    match pstep t1, pstep t2 with
    | none, none => none
    | mt1, mt2 =>
      let t1' := fromMaybe t1 mt1
      let t2' := fromMaybe t2 mt2
      some (App t1' t2')
  | TAbs ty t => do
    let t' ← pstep t
    some (TAbs ty t')
  | TApp (TAbs _ t) ty =>
    let t' := fromMaybe t (pstep t)
    some (substTyp t' 0 ty)
  | TApp t ty => do
    let t' ← pstep t
    some (TApp t' ty)
  | _ => none

/-! ## Contexts -/

/-- The type of term variable `x` (type variables bound after it are shifted over). -/
def getVar : Env → Nat → Option Typ
  | .Empty, _ => none
  | EBound e' _, x =>
    match getVar e' x with
    | some ty => some (tshift 0 ty)
    | none => none
  | EVar _ ty, 0 => some ty
  | EVar e' _, x' => getVar e' (x' - 1)

/-- The bound of type variable `x` (shifted over the type variables bound after it, as `getVar`
shifts a variable's type). Rocq's `getBound` (Impl.v) returns the bound unshifted, i.e. in the
environment where it was bound rather than in `e`; ETNA's Haskell FSUB (`src/Util.hs`) and Racket
(`src/Util.rkt`) workloads shift it, and the base code here follows them. Rocq's version is the
mutant `get_bound_no_shift`: it accepts `ΛA<:Top. ΛB<:(Top→A). λb:B. b b` at type `B→B` (it reads
`B`'s bound as `Top→B`), so for example
`TApp (TAbs Top (TAbs (Arr Top (TVar 0)) (Abs (TVar 0) (App (Var 0) (Var 0))))) Top` steps to a term
whose type is not a subtype of the input's. -/
def getBound : Env → Nat → Option Typ
  | .Empty, _ => none
  | EVar e' _, x' => getBound e' x'
  | EBound e' ty, x' =>
    /-| get_bound -/
    match (if x' = 0 then some ty else getBound e' (x' - 1)) with
    | some ty' => some (tshift 0 ty')
    | none => none
    /-|| get_bound_no_shift -/
    /-|
    if x' = 0 then some ty else getBound e' (x' - 1)
    -/
    /- |-/

/-! ## Well-formedness -/

def wfTyp (e : Env) (ty : Typ) : Bool :=
  match ty with
  | Top => true
  | TVar x =>
    match getBound e x with
    | some _ => true
    | _ => false
  | Arr ty1 ty2 => wfTyp e ty1 && wfTyp e ty2
  | All ty1 ty2 => wfTyp e ty1 && wfTyp (EBound e ty1) ty2

def wfTerm (e : Env) (t : Term) : Bool :=
  match t with
  | Var x =>
    match getVar e x with
    | some _ => true
    | _ => false
  | Abs ty1 t2 => wfTyp e ty1 && wfTerm (EVar e ty1) t2
  | App t1 t2 => wfTerm e t1 && wfTerm e t2
  | TAbs ty1 t2 => wfTyp e ty1 && wfTerm (EBound e ty1) t2
  | TApp t1 ty2 => wfTerm e t1 && wfTyp e ty2

def wfEnv : Env → Bool
  | .Empty => true
  | EVar e ty => wfTyp e ty && wfEnv e
  | EBound e ty => wfTyp e ty && wfEnv e

/-! ## Reduction -/

def ctxApp (c : Ctx) (t : Term) : Term :=
  match c with
  | Hole => t
  | AppFun c' t' => App (ctxApp c' t) t'
  | AppArg c' t' => App t' (ctxApp c' t)
  | TypFun c' ty => TApp (ctxApp c' t) ty

def multistep : Nat → (Term → Option Term) → Term → Option Term
  | 0, _, _ => none
  | fuel' + 1, step, e =>
    match step e with
    | none => some e
    | some e' => multistep fuel' step e'

def isNF : Term → Bool
  | Var _ => true
  | Abs _ t' => isNF t'
  | App (Abs _ _) _ => false
  | App t1 t2 => isNF t1 && isNF t2
  | TAbs _ t' => isNF t'
  | TApp (TAbs _ _) _ => false
  | TApp t' _ => isNF t'

/-! ## Typing -/

/-- Follow the bounds of a type variable until a non-variable type (at most `fuel` steps). -/
def promoteTVar : Nat → Env → Typ → Option Typ
  | 0, _, _ => none
  | fuel' + 1, e, TVar n =>
    match getBound e n with
    | some ty' => promoteTVar fuel' e ty'
    | _ => none
  | _, e, ty => if !(wfEnv e && wfTyp e ty) then none else some ty

/-- Subtyping `ty1 <: ty2` in `e`, with `fuel` bounding the recursion. -/
def subCheck : Nat → Env → Typ → Typ → Bool
  | 0, _, _, _ => false
  | _ + 1, e, ty1, Top => wfEnv e && wfTyp e ty1
  | fuel' + 1, e, TVar x1, ty2 =>
    if TVar x1 = ty2 then wfEnv e && wfTyp e (TVar x1)
    else
      match getBound e x1 with
      | some ty1' => subCheck fuel' e ty1' ty2
      | none => false
  | fuel' + 1, e, Arr s1 s2, Arr t1 t2 => subCheck fuel' e t1 s1 && subCheck fuel' e s2 t2
  | fuel' + 1, e, All s1 s2, All t1 t2 =>
    subCheck fuel' e t1 s1 && subCheck fuel' (EBound e t1) s2 t2
  | _, _, _, _ => false

/-- The type of `t` in `e` (`fuel` bounds `promoteTVar` and `subCheck`). -/
def getTyp (fuel : Nat) (e : Env) (t : Term) : Option Typ :=
  match t with
  | Var x => if wfEnv e then getVar e x else none
  | Abs ty1 t2 =>
    match getTyp fuel (EVar e ty1) t2 with
    | some ty2 => some (Arr ty1 ty2)
    | none => none
  | App t1 t2 =>
    match getTyp fuel e t1 with
    | none => none
    | some ty1 =>
      match promoteTVar fuel e ty1 with
      | some (Arr ty11 ty12) =>
        match getTyp fuel e t2 with
        | some ty2 => if subCheck fuel e ty2 ty11 then some ty12 else none
        | _ => none
      | _ => none
  | TAbs ty1 t2 =>
    match getTyp fuel (EBound e ty1) t2 with
    | some ty2 => some (All ty1 ty2)
    | _ => none
  | TApp t1 ty2 =>
    match getTyp fuel e t1 with
    | some ty1 =>
      match promoteTVar fuel e ty1 with
      | some (All ty11 ty12) =>
        if subCheck fuel e ty2 ty11 then some (tsubst ty12 0 ty2) else none
      | _ => none
    | _ => none

def typeCheck (e : Env) (t : Term) (ty : Typ) : Bool :=
  match getTyp 1000 e t with
  | some ty' => subCheck 1000 e ty' ty
  | none => false

end SystemF.Impl
