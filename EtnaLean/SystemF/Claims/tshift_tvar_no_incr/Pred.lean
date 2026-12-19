import EtnaLean.SystemF.Variants.Sb_tshift_tvar_no_incr
import EtnaLean.SystemF.Variants.SpecSb_tshift_tvar_no_incr
import EtnaLean.SystemF.Variants.SpecSf
/-!
# SystemF/tshift_tvar_no_incr: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred_systemf.py` (ephyra-mono, `experiments/semantic-diff/etna-lean`)
from the blind packet `blind-lean/SYSTEMF/tshift_tvar_no_incr/` (`Packet/Claim.lean` and `Packet/Pred.lean`). The
packet's `SystemF.Impl` is `SystemF.Sb_tshift_tvar_no_incr` here (the type checker is part of the code under test:
`Valid` and `member` use the buggy checker). `P` is the property on the buggy code
(`SpecSb_tshift_tvar_no_incr`), `Pf` the same property on the base code (`SpecSf`, whose input type and
reduct check use the base checker). b is `member`.
-/

namespace SystemF.Claims.tshift_tvar_no_incr
open SystemF Typ Term Env SystemF.Sb_tshift_tvar_no_incr SystemF.SpecLibSb_tshift_tvar_no_incr Etna

structure Input where
  t : Term
  deriving Repr

/-- Only valid inputs are classified (on the buggy type checker). -/
def Valid (x : Input) : Prop := (getTyp 40 .Empty x.t).isSome = true

section
open SystemF.SpecSb_tshift_tvar_no_incr
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

section
open SystemF.SpecSf
/-- The property P, on the base code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

/-! ## The blind predicate (verbatim) -/

/-- `ty` is a type variable. -/
def isTVar : Typ → Bool
  | TVar _ => true
  | _ => false

/-- `ty` has no free type variables when `d` type binders are in scope (start with `d = 0`). -/
def closedTyp : Typ → Nat → Bool
  | Top, _ => true
  | TVar n, d => decide (n < d)
  | Arr a b, d => closedTyp a d && closedTyp b d
  | All a b, d => closedTyp a d && closedTyp b (d + 1)

/-- A bound `b` that is not a type variable has a head constructor that can never be a subtype of
`hi` (`Top` below a non-`Top`; an arrow or quantifier below a type variable or the other one). -/
def boundClash (b hi : Typ) : Bool :=
  match b, hi with
  | Top, Top => false
  | Top, _ => true
  | Arr _ _, TVar _ => true
  | Arr _ _, All _ _ => true
  | All _ _, TVar _ => true
  | All _ _, Arr _ _ => true
  | _, _ => false

/-- `TVar i <: hi` cannot hold: `hi` is neither `Top` nor `TVar i`, and the bound of type variable
`i` in `bs` clashes with `hi`. -/
def tvarNotBelow (bs : List Typ) (i : Nat) (hi : Typ) : Bool :=
  hi != Top && hi != TVar i &&
    match bs[i]? with
    | some b => boundClash b hi
    | none => false

/-- `lo <: TVar n` cannot hold: `lo` is not a type variable, or is a type variable that
`tvarNotBelow` rules out. -/
def notBelowTVar (bs : List Typ) (lo : Typ) (n : Nat) : Bool :=
  match lo with
  | TVar i => tvarNotBelow bs i (TVar n)
  | _ => true

/-- A leaf `TVar n` (at depth `p` under the scanned type's own quantifiers, compared covariantly if
`co`) of a type written inside the redex body at inner depth `d` (`d` inner `TAbs` before it) and
read at a use under `m > d` inner `TAbs`:
- `n = d + p`, the leaf names `X` where it is written (the step puts `S` there) but the checker
  reads `TVar n`, an inner binder;
- `d + p < n < m + p`, the leaf names a binder outside the redex where it is written, but is read
  as the inner binder `TVar n` (the step leaves `TVar (n - 1)`);
- `n = m + p`, the checker reads the leaf as `X` and instantiates it with `S` (the step leaves
  `TVar (n - 1)`).
In each case the two meanings are not subtypes of each other in the compared direction. -/
def innerLeafFails (s : Typ) (d m : Nat) (co : Bool) (n p : Nat) (bs : List Typ) : Bool :=
  if n == d + p then
    if co then notBelowTVar bs s n else tvarNotBelow bs n s
  else if d + p < n && n < m + p then
    if co then tvarNotBelow bs (n - 1) (TVar n) else tvarNotBelow bs n (TVar (n - 1))
  else if n == m + p then
    if co then tvarNotBelow bs (n - 1) s else notBelowTVar bs s (n - 1)
  else false

/-- A leaf `TVar n` (depth `p`, covariant if `co`) of a type written outside the redex and read at a
use under `m` inner `TAbs`:
- `n = m + p`, the checker reads the leaf as `X` and instantiates it with `S`, while it still means
  `TVar n` after the step;
- `n > m + p`, the checker reads it as the outer binder `TVar (n - 1)` (after instantiating `X`),
  while it still means `TVar n`.
In each case the two meanings are not subtypes of each other in the compared direction. -/
def outerLeafFails (s : Typ) (m : Nat) (co : Bool) (n p : Nat) (bs : List Typ) : Bool :=
  if n == m + p then
    if co then tvarNotBelow bs n s else notBelowTVar bs s n
  else if n > m + p then
    if co then tvarNotBelow bs n (TVar (n - 1)) else tvarNotBelow bs (n - 1) (TVar n)
  else false

/-- Some leaf `TVar n` of `ty` satisfies `leaf co n p (path ++ bs)`, where `co` is its polarity
(flipped by arrow domains and quantifier bounds), `p` the number of quantifiers above it inside `ty`
and `path` their bounds (innermost first). -/
def someLeaf (leaf : Bool → Nat → Nat → List Typ → Bool) (bs : List Typ) :
    Typ → Bool → Nat → List Typ → Bool
  | Top, _, _, _ => false
  | TVar n, co, p, path => leaf co n p (path ++ bs)
  | Arr a b, co, p, path => someLeaf leaf bs a (!co) p path || someLeaf leaf bs b co p path
  | All a b, co, p, path =>
    someLeaf leaf bs a (!co) p path || someLeaf leaf bs b co (p + 1) (a :: path)

/-- `leaf` lifted to the body of a quantifier that a type application removes: only leaves naming
a binder outside that quantifier (`n > p`), seen as `TVar (n - 1)`. -/
def outsideQuantifier (leaf : Bool → Nat → Nat → List Typ → Bool)
    (co : Bool) (n p : Nat) (bs : List Typ) : Bool :=
  decide (n > p) && leaf co (n - 1) p bs

/-- `t` contains no redex (`App (Abs _ _) _` or `TApp (TAbs _ _) _`). -/
def noRedex : Term → Bool
  | Var _ => true
  | Abs _ t => noRedex t
  | TAbs _ t => noRedex t
  | App (Abs _ _) _ => false
  | App a b => noRedex a && noRedex b
  | TApp (TAbs _ _) _ => false
  | TApp t _ => noRedex t

/-- How the end of the inner spine uses its variable. -/
inductive Use where
  | var
  | app
  | tapp

/-- The part of a type that a use returns: the type itself for `var`, the codomain of an arrow for
`app`, the body of a quantifier for `tapp`. -/
def useResult : Use → Typ → Option Typ
  | .var, ty => some ty
  | .app, Arr _ b => some b
  | .tapp, All _ b => some b
  | _, _ => none

/-- Some covariant leaf of the use's result `r` fails with `leaf`; for `tapp` only leaves naming a
binder outside the instantiated quantifier count. -/
def resultFails (u : Use) (leaf : Bool → Nat → Nat → List Typ → Bool) (bs : List Typ)
    (r : Typ) : Bool :=
  match u with
  | .tapp => someLeaf (outsideQuantifier leaf) bs r true 0 []
  | _ => someLeaf leaf bs r true 0 []

/-- A use `u` of a variable with annotation `a` under the inner `TAbs` bounds `ib` (innermost
first) of a redex `TApp (TAbs _ body) s` whose outer spine has `TAbs` bounds `ob`. `dx = some d`:
the variable is bound in the redex body under `d < ib.length` inner `TAbs`; `dx = none`: it is
bound in the outer spine. The use fails when
- the use's result taken from `a` has a failing leaf;
- `a` is `TVar k`, an inner type variable (`k < ib.length`, and `k < d` for an inner variable),
  whose bound's result has a failing leaf (written at inner depth `ib.length - 1 - k`);
- (`app`/`tapp`) the variable is inner with `a = TVar d` (it has type `X`), so after the step it
  has type `S`, which is not a type variable and cannot be applied this way.
For `tapp` through `S`, `S` must be closed. -/
def useFails (u : Use) (s : Typ) (ib ob : List Typ) (dx : Option Nat) (a : Typ) : Bool :=
  let m := ib.length
  let bs := ib ++ ob
  let closedOk := match u with
    | .tapp => closedTyp s 0
    | _ => true
  let fromAnnotation := match useResult u a, dx with
    | some r, some d => decide (d < m) && closedOk && resultFails u (innerLeafFails s d m) bs r
    | some r, none => resultFails u (outerLeafFails s m) bs r
    | none, _ => false
  let fromBound := match u, a with
    | .var, _ => false
    | _, TVar k =>
      decide (k < m) && (match dx with | some d => decide (k < d) | none => true) && closedOk &&
        match ib[k]? with
        | some bd => match useResult u bd with
          | some r => resultFails u (innerLeafFails s (m - 1 - k) m) bs r
          | none => false
        | none => false
    | _, _ => false
  let sCannotBeUsed := match u, a, dx with
    | .var, _, _ => false
    | _, TVar k, some d => decide (d < m) && k == d && !isTVar s && (useResult u s).isNone
    | _, _, _ => false
  fromAnnotation || fromBound || sCannotBeUsed

/-- Annotation of term variable `j` and where it is bound: `ctx` are the inner spine's `Abs`
annotations with the inner depth of each (innermost first), `gamma` the outer spine's `Abs`
annotations (innermost first). -/
def lookupVar (gamma : List Typ) (ctx : List (Typ × Nat)) (j : Nat) : Option (Typ × Option Nat) :=
  match ctx[j]? with
  | some (a, d) => some (a, some d)
  | none => (gamma[j - ctx.length]?).map fun a => (a, none)

/-- The redex body `t` is an inner spine (bounds `ib`, variables `ctx`) ending in a failing use. -/
def bodyFails (s : Typ) (gamma ob : List Typ) : Term → List Typ → List (Typ × Nat) → Bool
  | Var j, ib, ctx =>
    match lookupVar gamma ctx j with
    | some (a, dx) => useFails .var s ib ob dx a
    | none => false
  | App (Var j) u, ib, ctx =>
    noRedex u &&
      match lookupVar gamma ctx j with
      | some (a, dx) => useFails .app s ib ob dx a
      | none => false
  | TApp (Var j) _, ib, ctx =>
    match lookupVar gamma ctx j with
    | some (a, dx) => useFails .tapp s ib ob dx a
    | none => false
  | Abs a t, ib, ctx => bodyFails s gamma ob t ib ((a, ib.length) :: ctx)
  | TAbs b t, ib, ctx => bodyFails s gamma ob t (b :: ib) ctx
  | _, _, _ => false

/-- `t` is an outer spine (`Abs` annotations `gamma`, `TAbs` bounds `ob`, innermost first) ending in
a type redex `TApp (TAbs _ body) s` whose body fails. -/
def spineFails : Term → List Typ → List Typ → Bool
  | Abs a t, gamma, ob => spineFails t (a :: gamma) ob
  | TAbs b t, gamma, ob => spineFails t gamma (b :: ob)
  | TApp (TAbs _ body) s, gamma, ob => bodyFails s gamma ob body [] []
  | _, _, _ => false

/-- b(x): see the module doc. -/
def member (x : Input) : Bool := spineFails x.t [] []


end SystemF.Claims.tshift_tvar_no_incr
