import EtnaLean.SystemF.Variants.Sb_shift_var_no_incr
import EtnaLean.SystemF.Variants.SpecSb_shift_var_no_incr
import EtnaLean.SystemF.Variants.SpecSf
/-!
# SystemF/shift_var_no_incr: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred_systemf.py` (ephyra-mono, `experiments/semantic-diff/etna-lean`)
from the blind packet `blind-lean/SYSTEMF/shift_var_no_incr/` (`Packet/Claim.lean` and `Packet/Pred.lean`). The
packet's `SystemF.Impl` is `SystemF.Sb_shift_var_no_incr` here (the type checker is part of the code under test:
`Valid` and `member` use the buggy checker). `P` is the property on the buggy code
(`SpecSb_shift_var_no_incr`), `Pf` the same property on the base code (`SpecSf`, whose input type and
reduct check use the base checker). b is `member`.
-/

namespace SystemF.Claims.shift_var_no_incr
open SystemF Typ Term Env SystemF.Sb_shift_var_no_incr SystemF.SpecLibSb_shift_var_no_incr Etna

structure Input where
  t : Term
  deriving Repr

/-- Only valid inputs are classified (on the buggy type checker). -/
def Valid (x : Input) : Prop := (getTyp 40 .Empty x.t).isSome = true

section
open SystemF.SpecSb_shift_var_no_incr
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

section
open SystemF.SpecSf
/-- The property P, on the base code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

/-! ## The blind predicate (verbatim) -/

/-- The term contains no redex: no `App (Abs _ _) _` and no `TApp (TAbs _ _) _` anywhere. -/
def noRedex : Term → Bool
  | Var _ => true
  | Abs _ t => noRedex t
  | App (Abs _ _) _ => false
  | App t u => noRedex t && noRedex u
  | TAbs _ t => noRedex t
  | TApp (TAbs _ _) _ => false
  | TApp t _ => noRedex t

/-- A variable annotated with this type cannot be applied to a term: its head is `Top` or `All`. -/
def notAppHead : Option Typ → Bool
  | some Top => true
  | some (All _ _) => true
  | _ => false

/-- A variable annotated with this type cannot be applied to a type: its head is `Top` or `Arr`. -/
def notTAppHead : Option Typ → Bool
  | some Top => true
  | some (Arr _ _) => true
  | _ => false

/-- The heads of `B` and `A` show `B` is no subtype of `A`: `A` is not `Top`, and `B` is `Top`, or
an arrow while `A` is not, or a quantifier while `A` is not. -/
def headClash (B A : Typ) : Bool :=
  match B, A with
  | _, Top => false
  | Top, _ => true
  | Arr _ _, Arr _ _ => false
  | Arr _ _, _ => true
  | All _ _, All _ _ => false
  | All _ _, _ => true
  | TVar _, _ => false

/-- Some free variable of `arg` (read under its own `n` term binders, so `Var i` with `n ≤ i`
names entry `i - n` of `L`) is in the head of an application to a term (resp. a type) although
its entry in `L` cannot head one. -/
def argHeadBad (L : List Typ) : Nat → Term → Bool
  | n, App (Var i) u => (n ≤ i && notAppHead L[i - n]?) || argHeadBad L n u
  | n, TApp (Var i) _ => n ≤ i && notTAppHead L[i - n]?
  | n, Abs _ t => argHeadBad L (n + 1) t
  | n, TAbs _ t => argHeadBad L n t
  | n, App t u => argHeadBad L n t || argHeadBad L n u
  | n, TApp t _ => argHeadBad L n t
  | _, Var _ => false

/-- Walking the body of a redex `App (Abs _ body) arg` (`d` term binders deep inside `body`, with
`bs` their annotations, innermost first; `ctx` the binder list of the redex): some use `Var d` of the
redex's parameter under `d ≥ 1` binders of `body` is such that `arg`, read with binder list
`bs ++ ctx` at the use site, has a free variable in a head position it cannot fill
(`argHeadBad`), or `arg = Var j` and the use is the head of an application to a term (resp. a
type) that entry `j` of `bs ++ ctx` cannot head. -/
def bodyUseBad (ctx : List Typ) (arg : Term) (bs : List Typ) (d : Nat) : Term → Bool
  | Var n => n == d && d ≥ 1 && argHeadBad (bs ++ ctx) 0 arg
  | App (Var n) u =>
    (n == d && d ≥ 1 && (argHeadBad (bs ++ ctx) 0 arg ||
      match arg with
      | Var j => notAppHead (bs ++ ctx)[j]?
      | _ => false))
    || bodyUseBad ctx arg bs d u
  | TApp (Var n) _ =>
    n == d && d ≥ 1 && (argHeadBad (bs ++ ctx) 0 arg ||
      match arg with
      | Var j => notTAppHead (bs ++ ctx)[j]?
      | _ => false)
  | Abs C t => bodyUseBad ctx arg (C :: bs) (d + 1) t
  | TAbs _ t => bodyUseBad ctx arg bs d t
  | App t u => bodyUseBad ctx arg bs d t || bodyUseBad ctx arg bs d u
  | TApp t _ => bodyUseBad ctx arg bs d t

/-- Class B (an ill-typed use): the term has exactly one redex, a β-redex `App (Abs _ body) arg`
(with `ctx` the binder list of the current position), and `bodyUseBad` holds for it. -/
def illTypedUse (ctx : List Typ) : Term → Bool
  | App (Abs _ body) arg => noRedex body && noRedex arg && bodyUseBad ctx arg [] 0 body
  | Abs C t => illTypedUse (C :: ctx) t
  | TAbs _ t => illTypedUse ctx t
  | TApp (TAbs _ _) _ => false
  | TApp t _ => illTypedUse ctx t
  | App t u => (illTypedUse ctx t && noRedex u) || (noRedex t && illTypedUse ctx u)
  | Var _ => false

/-- `t` is a chain of `Abs` / `TAbs` binders ending in `Var k'`, where `k'` is `k` plus the number of
`Abs` binders of the chain (the variable bound `k` term binders above the chain); the result is the
chain's `Abs` annotations, innermost first. -/
def useChain : Nat → Term → Option (List Typ)
  | k, Var n => if n = k then some [] else none
  | k, Abs B t => (useChain (k + 1) t).map (· ++ [B])
  | k, TAbs _ t => useChain k t
  | _, _ => none

/-- At a position with binder list `ctx`: the term is `App (Abs A body) (Var j)` whose `body` is a
binder chain with `k ≥ 1` `Abs` binders returning the parameter (`useChain 0 body = some bs`), and
entry `j` of `bs ++ ctx` (the binder that the name `j` denotes at the use site) clashes in head
with `A` (`headClash`). -/
def capturedClash (ctx : List Typ) : Term → Bool
  | App (Abs A body) (Var j) =>
    match useChain 0 body with
    | some bs =>
      match (bs ++ ctx)[j]? with
      | some B => bs.length ≥ 1 && headClash B A
      | none => false
    | none => false
  | _ => false

/-- Class A (a well-typed reduct of the wrong type): the term is a chain of `Abs` / `TAbs` binders
around a term satisfying `capturedClash` (with `ctx` the binder list collected so far). -/
def wrongTypeUse (ctx : List Typ) : Term → Bool
  | Abs C t => wrongTypeUse (C :: ctx) t
  | TAbs _ t => wrongTypeUse ctx t
  | t => capturedClash ctx t

/-- b(x): a β-redex substitutes an argument with a free variable under at least one term binder of
its body, where that variable's name, read at the use site, denotes a binder whose annotation
either clashes in head with the parameter type, with the use returned directly to the top
(`wrongTypeUse`), or cannot fill the head position the variable occupies (`illTypedUse`). -/
def member (x : Input) : Bool := wrongTypeUse [] x.t || illTypedUse [] x.t


end SystemF.Claims.shift_var_no_incr
