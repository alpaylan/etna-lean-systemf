import EtnaLean.SystemF.Variants.Sb_shift_typ_tabs_no_incr
import EtnaLean.SystemF.Variants.SpecSb_shift_typ_tabs_no_incr
import EtnaLean.SystemF.Variants.SpecSf
/-!
# SystemF/shift_typ_tabs_no_incr: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred_systemf.py` (ephyra-mono, `experiments/semantic-diff/etna-lean`)
from the blind packet `blind-lean/SYSTEMF/shift_typ_tabs_no_incr/` (`Packet/Claim.lean` and `Packet/Pred.lean`). The
packet's `SystemF.Impl` is `SystemF.Sb_shift_typ_tabs_no_incr` here (the type checker is part of the code under test:
`Valid` and `member` use the buggy checker). `P` is the property on the buggy code
(`SpecSb_shift_typ_tabs_no_incr`), `Pf` the same property on the base code (`SpecSf`, whose input type and
reduct check use the base checker). b is `member`.
-/

namespace SystemF.Claims.shift_typ_tabs_no_incr
open SystemF Typ Term Env SystemF.Sb_shift_typ_tabs_no_incr SystemF.SpecLibSb_shift_typ_tabs_no_incr Etna

structure Input where
  t : Term
  deriving Repr

/-- Only valid inputs are classified (on the buggy type checker). -/
def Valid (x : Input) : Prop := (getTyp 40 .Empty x.t).isSome = true

section
open SystemF.SpecSb_shift_typ_tabs_no_incr
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

section
open SystemF.SpecSf
/-- The property P, on the base code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

/-! ## The blind predicate (verbatim) -/

/-- The type variable bound `b` blocks the application `App (Var j) u` of a variable of that
type variable: `b` is `Top` or quantified, or `b` is an arrow `Arr d _` whose domain `d` cannot
be a supertype of `u`'s type, judged by head constructors only (`u` an abstraction and `d` not an
arrow, `u` a type abstraction and `d` not quantified, or `u` the variable itself and `d`
quantified). -/
def blocksApp (b : Typ) (j : Nat) (u : Term) : Bool :=
  match b with
  | Top => true
  | All _ _ => true
  | TVar _ => false
  | Arr d _ =>
    match u, d with
    | Abs _ _, All _ _ => true
    | Abs _ _, TVar _ => true
    | TAbs _ _, Arr _ _ => true
    | TAbs _ _, TVar _ => true
    | Var n, All _ _ => n == j
    | _, _ => false

/-- The type variable bound `b` blocks the type application `TApp (Var _) ty` of a variable of
that type variable: `b` is `Top` or an arrow, or `b` is `All b1 _` and `ty` (a `Top`, arrow or
quantified type) has a head constructor different from that of a non-`Top` bound `b1`. -/
def blocksTApp (b : Typ) (ty : Typ) : Bool :=
  match b with
  | Top => true
  | Arr _ _ => true
  | TVar _ => false
  | All b1 _ =>
    match ty, b1 with
    | Top, Top => false
    | Top, _ => true
    | Arr _ _, All _ _ => true
    | Arr _ _, TVar _ => true
    | All _ _, Arr _ _ => true
    | All _ _, TVar _ => true
    | _, _ => false

/-- `e` contains, reachable through non-redex nodes, a use of the term variable `j` (counted from
`e`'s root) as a function or type function that the bound `b` blocks (`blocksApp`,
`blocksTApp`). -/
def blockedUse (b : Typ) (j : Nat) : Term → Bool
  | Var _ => false
  | Abs _ t => blockedUse b (j + 1) t
  | TAbs _ t => blockedUse b j t
  | App (Abs _ _) _ => false
  | App (Var n) u => (n == j && blocksApp b j u) || blockedUse b j u
  | App t u => blockedUse b j t || blockedUse b j u
  | TApp (TAbs _ _) _ => false
  | TApp (Var n) ty => n == j && blocksTApp b ty
  | TApp t _ => blockedUse b j t

/-- The first non-variable bound reached from the `n`-th entry of `outs` (type binder bounds,
innermost first) by following type-variable bounds through `outs` (at most `fuel` steps). -/
def resolveBound : Nat → List Typ → Nat → Option Typ
  | 0, _, _ => none
  | fuel + 1, outs, n =>
    match outs[n]? with
    | some (TVar m) => resolveBound fuel (outs.drop (n + 1)) m
    | some b => some b
    | none => none

/-- The argument side. `k` is the number of type abstractions of the redex body enclosing the
substituted occurrence; `outs` the bounds of those type abstractions followed by those of the
context around the redex (innermost first); `bs` the bounds of the argument's own type abstractions
enclosing the current position (innermost first). True when the argument contains, through
non-redex nodes, an abstraction `Abs (TVar i) e` whose annotation names one of the argument's own
type abstractions (`i < bs.length`), such that the type binder `k` positions further out than
`TVar i` (in `bs ++ outs`) has a bound that blocks a use of the abstraction's variable in `e`.
A bound found in `bs` must not be a type variable; one found in `outs` is resolved through `outs`. -/
def argHit (k : Nat) (outs : List Typ) (bs : List Typ) : Term → Bool
  | Var _ => false
  | Abs (TVar i) e =>
    (i < bs.length &&
      (match (if i + k < bs.length then bs[i + k]?
              else resolveBound (outs.length + 1) outs (i + k - bs.length)) with
       | some b => blockedUse b 0 e
       | none => false)) ||
    argHit k outs bs e
  | Abs _ e => argHit k outs bs e
  | TAbs b t => argHit k outs (b :: bs) t
  | App (Abs _ _) _ => false
  | App t u => argHit k outs bs t || argHit k outs bs u
  | TApp (TAbs _ _) _ => false
  | TApp t _ => argHit k outs bs t

/-- The body side. `x` is the index of the redex's variable at the current position, `k` the
number of the body's type abstractions passed so far, `outs` their bounds followed by the
context's (innermost first). True when the body contains, through non-redex nodes, an occurrence
`Var x` under at least one type abstraction of the body, for which `argHit k outs [] arg` holds. -/
def bodyHit (arg : Term) (x k : Nat) (outs : List Typ) : Term → Bool
  | Var n => n == x && k != 0 && argHit k outs [] arg
  | Abs _ t => bodyHit arg (x + 1) k outs t
  | TAbs c t => bodyHit arg x (k + 1) (c :: outs) t
  | App (Abs _ _) _ => false
  | App t u => bodyHit arg x k outs t || bodyHit arg x k outs u
  | TApp (TAbs _ _) _ => false
  | TApp t _ => bodyHit arg x k outs t

/-- `t` contains, through non-redex nodes, a beta redex `App (Abs _ body) arg` with
`bodyHit arg 0 0 ctx body`; `ctx` collects the bounds of the type abstractions passed (innermost
first). -/
def hasHitRedex (ctx : List Typ) : Term → Bool
  | Var _ => false
  | Abs _ t => hasHitRedex ctx t
  | TAbs b t => hasHitRedex (b :: ctx) t
  | App (Abs _ body) arg => bodyHit arg 0 0 ctx body
  | App t u => hasHitRedex ctx t || hasHitRedex ctx u
  | TApp (TAbs _ _) _ => false
  | TApp t _ => hasHitRedex ctx t

/-- b(x). -/
def member (x : Input) : Bool := hasHitRedex [] x.t


end SystemF.Claims.shift_typ_tabs_no_incr
