import EtnaLean.SystemF.Variants.Sb_tsubst_all_no_tshift
import EtnaLean.SystemF.Variants.SpecSb_tsubst_all_no_tshift
import EtnaLean.SystemF.Variants.SpecSf
/-!
# SystemF/tsubst_all_no_tshift: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred_systemf.py` (ephyra-mono, `experiments/semantic-diff/etna-lean`)
from the blind packet `blind-lean/SYSTEMF/tsubst_all_no_tshift/` (`Packet/Claim.lean` and `Packet/Pred.lean`). The
packet's `SystemF.Impl` is `SystemF.Sb_tsubst_all_no_tshift` here (the type checker is part of the code under test:
`Valid` and `member` use the buggy checker). `P` is the property on the buggy code
(`SpecSb_tsubst_all_no_tshift`), `Pf` the same property on the base code (`SpecSf`, whose input type and
reduct check use the base checker). b is `member`.
-/

namespace SystemF.Claims.tsubst_all_no_tshift
open SystemF Typ Term Env SystemF.Sb_tsubst_all_no_tshift SystemF.SpecLibSb_tsubst_all_no_tshift Etna

structure Input where
  t : Term
  deriving Repr

/-- Only valid inputs are classified (on the buggy type checker). -/
def Valid (x : Input) : Prop := (getTyp 40 .Empty x.t).isSome = true

section
open SystemF.SpecSb_tsubst_all_no_tshift
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

section
open SystemF.SpecSf
/-- The property P, on the base code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

/-! ## The blind predicate (verbatim) -/

/-- `occursAt v pos ty`: the type variable `TVar v` (index counted at the root of `ty`, raised by
one under each `All` body) occurs in `ty` at a positive (`pos = true`) or negative (`pos = false`)
position (arrow domains and `All` bounds flip the polarity). -/
def occursAt (v : Nat) (pos : Bool) : Typ → Bool
  | Top => false
  | TVar y => pos && y == v
  | Arr s t => occursAt v (!pos) s || occursAt v pos t
  | All s t => occursAt v (!pos) s || occursAt (v + 1) pos t

/-- `hasFreeAt cut pos a`: the type `a` has a type variable `TVar m` at polarity `pos` that lies at
least `cut` binders outside the root of `a` (`m ≥ cut + d` at `All`-depth `d` inside `a`; with
`cut = 0`: a free type variable of `a`). -/
def hasFreeAt (cut : Nat) (pos : Bool) : Typ → Bool
  | Top => false
  | TVar m => pos && cut ≤ m
  | Arr s t => hasFreeAt cut (!pos) s || hasFreeAt cut pos t
  | All s t => hasFreeAt cut (!pos) s || hasFreeAt (cut + 1) pos t

/-- `annHit a nt ann`: inside the body of a type redex with argument `a`, the annotation or bound
`ann`, met after `nt ≥ 1` type abstractions of the body (the redex variable is `TVar nt` at its
root), contains the redex variable, and `a` has a free type variable, with opposite polarities
(`ann` itself sits in negative position of the body's type). -/
def annHit (a : Typ) (nt : Nat) (ann : Typ) : Bool :=
  1 ≤ nt &&
    ((occursAt nt true ann && hasFreeAt 0 false a) ||
     (occursAt nt false ann && hasFreeAt 0 true a))

/-- `resultHit a nt xs v pos e ty`: `ty` is the type, written in the body of a type redex with
argument `a` after `xs` of the body's `nt` type abstractions, that ends up as the result type of
the body (positive in the body's type). At some `All`-depth `e` inside `ty` the redex variable
(`TVar v`, `v = xs + e`) occurs at polarity `pos`, `nt ≥ 1`, and `a` has, at the same polarity, a
free type variable `k` binders outside its root with `xs ≥ 1` (any `k`) or `k ≥ e`. -/
def resultHit (a : Typ) (nt xs : Nat) (v : Nat) (pos : Bool) (e : Nat) : Typ → Bool
  | Top => false
  | TVar y => y == v && 1 ≤ nt && hasFreeAt (if 1 ≤ xs then 0 else e) pos a
  | Arr s t => resultHit a nt xs v (!pos) e s || resultHit a nt xs v pos e t
  | All s t => resultHit a nt xs v (!pos) e s || resultHit a nt xs (v + 1) pos (e + 1) t

/-- `resultSource absAnns tabsBnds nt hd`: the type, written in the body, that becomes the result
type of the head `hd` ending the body's binder chain, with the number of the body's type
abstractions before it: for `Var j`, the annotation of the body's `Abs` binding `j`; for
`App (Var j) u`, the codomain `c` of that annotation when it is `Arr d c`, or of the bound
`Arr d c` of the body's type abstraction that the annotation names. (`absAnns`: the body's `Abs`
annotations, innermost first, each with the type abstractions before it; `tabsBnds`: the body's
type-abstraction bounds, innermost first; `nt`: the body's type abstractions.) -/
def resultSource (absAnns : List (Typ × Nat)) (tabsBnds : List Typ) (nt : Nat) :
    Term → Option (Typ × Nat)
  | Var j => absAnns[j]?
  | App (Var j) _ =>
    match absAnns[j]? with
    | some (Arr _ c, xr) => some (c, xr)
    | some (TVar y, xr) =>
      if y < xr then
        match tabsBnds[y + (nt - xr)]? with
        | some (Arr _ c) => some (c, xr - 1 - y)
        | _ => none
      else none
    | _ => none
  | _ => none

/-- `isChainToHead t`: `t` is a chain of `Abs` / `TAbs` binders ending in a head `Var j` or
`App (Var j) u` (any `u`). -/
def isChainToHead : Term → Bool
  | Abs _ t => isChainToHead t
  | TAbs _ t => isChainToHead t
  | Var _ => true
  | App (Var _) _ => true
  | _ => false

/-- `bodyHit a absAnns tabsBnds nt t`: in `t`, the rest of a binder chain that is the body of a
type redex with argument `a` (accumulators as in `resultSource`), an `Abs` annotation or `TAbs`
bound is hit (`annHit`), or the result type of the chain's head is (`resultHit` on its
`resultSource`). -/
def bodyHit (a : Typ) : List (Typ × Nat) → List Typ → Nat → Term → Bool
  | absAnns, tabsBnds, nt, Abs ann t =>
    annHit a nt ann || bodyHit a ((ann, nt) :: absAnns) tabsBnds nt t
  | absAnns, tabsBnds, nt, TAbs bnd t =>
    annHit a nt bnd || bodyHit a absAnns (bnd :: tabsBnds) (nt + 1) t
  | absAnns, tabsBnds, nt, hd =>
    match resultSource absAnns tabsBnds nt hd with
    | some (ty, xs) => resultHit a nt xs xs true 0 ty
    | none => false

/-- `outerHit t`: `t` is a chain of `Abs` / `TAbs` binders around a type redex
`TApp (TAbs _ body) a` whose body is a binder chain to a head (`isChainToHead`) and is hit
(`bodyHit`). -/
def outerHit : Term → Bool
  | Abs _ t => outerHit t
  | TAbs _ t => outerHit t
  | TApp (TAbs _ body) a => isChainToHead body && bodyHit a [] [] 0 body
  | _ => false

/-- b(x): see `outerHit`. -/
def member (x : Input) : Bool := outerHit x.t


end SystemF.Claims.tsubst_all_no_tshift
