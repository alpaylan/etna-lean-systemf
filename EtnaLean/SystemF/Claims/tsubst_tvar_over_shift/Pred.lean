import EtnaLean.SystemF.Variants.Sb_tsubst_tvar_over_shift
import EtnaLean.SystemF.Variants.SpecSb_tsubst_tvar_over_shift
import EtnaLean.SystemF.Variants.SpecSf
/-!
# SystemF/tsubst_tvar_over_shift: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred_systemf.py` (ephyra-mono, `experiments/semantic-diff/etna-lean`)
from the blind packet `blind-lean/SYSTEMF/tsubst_tvar_over_shift/` (`Packet/Claim.lean` and `Packet/Pred.lean`). The
packet's `SystemF.Impl` is `SystemF.Sb_tsubst_tvar_over_shift` here (the type checker is part of the code under test:
`Valid` and `member` use the buggy checker). `P` is the property on the buggy code
(`SpecSb_tsubst_tvar_over_shift`), `Pf` the same property on the base code (`SpecSf`, whose input type and
reduct check use the base checker). b is `member`.
-/

namespace SystemF.Claims.tsubst_tvar_over_shift
open SystemF Typ Term Env SystemF.Sb_tsubst_tvar_over_shift SystemF.SpecLibSb_tsubst_tvar_over_shift Etna

structure Input where
  t : Term
  deriving Repr

/-- Only valid inputs are classified (on the buggy type checker). -/
def Valid (x : Input) : Prop := (getTyp 40 .Empty x.t).isSome = true

section
open SystemF.SpecSb_tsubst_tvar_over_shift
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

section
open SystemF.SpecSf
/-- The property P, on the base code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

/-! ## The blind predicate (verbatim) -/

/-- `ty`, written at level `x`, contains an inner reference (`TVar y`, `1 ≤ y < level`; the level
grows under the body of each `All`). -/
def innerRef (x : Nat) : Typ → Bool
  | TVar y => 1 ≤ y && y < x
  | Arr a b => innerRef x a || innerRef x b
  | All a b => innerRef x a || innerRef (x + 1) b
  | Top => false

/-- `ty`, written at level `x`, mentions the redex binder (`TVar x`, shifted under each `All`). -/
def typMentionsBinder (x : Nat) : Typ → Bool
  | TVar y => y == x
  | Arr a b => typMentionsBinder x a || typMentionsBinder x b
  | All a b => typMentionsBinder x a || typMentionsBinder (x + 1) b
  | Top => false

/-- Some annotation, bound or type argument of `t` (at level `x`) mentions the redex binder. -/
def termMentionsBinder (x : Nat) : Term → Bool
  | Var _ => false
  | Abs D b => typMentionsBinder x D || termMentionsBinder x b
  | TAbs E b => typMentionsBinder x E || termMentionsBinder (x + 1) b
  | App f a => termMentionsBinder x f || termMentionsBinder x a
  | TApp f ty => typMentionsBinder x ty || termMentionsBinder x f

/-- `t` contains no redex (`App (Abs _ _) _`, `TApp (TAbs _ _) _`). -/
def redexFree : Term → Bool
  | Var _ => true
  | Abs _ b => redexFree b
  | TAbs _ b => redexFree b
  | App (Abs _ _) _ => false
  | App f a => redexFree f && redexFree a
  | TApp (TAbs _ _) _ => false
  | TApp f _ => redexFree f

/-- `t` contains no type application at all (so neither a type redex nor a checker `tsubst`). -/
def noTApp : Term → Bool
  | Var _ => true
  | Abs _ b => noTApp b
  | TAbs _ b => noTApp b
  | App f a => noTApp f && noTApp a
  | TApp _ _ => false

/-- `t` contains a term application. -/
def hasApp : Term → Bool
  | Var _ => false
  | Abs _ b => hasApp b
  | TAbs _ b => hasApp b
  | App _ _ => true
  | TApp f _ => hasApp f

/-- No `Abs` annotation or `TAbs` bound of `t` (at level `x`) contains an inner reference. -/
def annotationsClean (x : Nat) : Term → Bool
  | Var _ => true
  | Abs D b => !innerRef x D && annotationsClean x b
  | TAbs E b => !innerRef x E && annotationsClean (x + 1) b
  | App f a => annotationsClean x f && annotationsClean x a
  | TApp f _ => annotationsClean x f

/-- The type is present and is `Top`, an arrow or a quantifier (not a type variable). -/
def nonVarBound : Option Typ → Bool
  | some (TVar _) => false
  | some _ => true
  | none => false

/-- The bound is `Top` or a quantifier, so no term application can promote through it. -/
def noArrowBound : Typ → Bool
  | Top => true
  | All _ _ => true
  | _ => false

/-- `ty` (a type inside the redex body's type; `bs` the bounds of the enclosing `All`s of that
type, innermost first, so the level is `bs.length`; `pos` the polarity) has an inner reference
`TVar y` at a positive position, or at a negative position where the binder `y - 1` (the next
binder inside the one referenced) has a bound that is not a type variable. -/
def witnessedInnerRef (pos : Bool) (bs : List Typ) : Typ → Bool
  | TVar y => 1 ≤ y && y < bs.length && (pos || nonVarBound bs[y - 1]?)
  | Arr a b => witnessedInnerRef (!pos) bs a || witnessedInnerRef pos bs b
  | All a b => witnessedInnerRef (!pos) bs a || witnessedInnerRef pos (a :: bs) b
  | Top => false

/-- Family 1 (the checker's instantiation goes wrong): the body of the redex
`TApp (TAbs B body) A` (in `e`) has no redex and no type application, its annotations have no
inner reference, its applications cannot promote through the redex binder (no application, or the
binder is unused, or its bound is `Top`/a quantifier, or `A = B`), and the body's type has a
witnessed inner reference. -/
def instantiationBreaks (e : Env) (B : Typ) (body : Term) (A : Typ) : Bool :=
  redexFree body && noTApp body && annotationsClean 0 body &&
  (!hasApp body || !termMentionsBinder 0 body || noArrowBound B || A == B) &&
  match getTyp 40 (EBound e B) body with
  | some U => witnessedInnerRef true [] U
  | none => false

/-- A type argument `TApp (Var k) (TVar y)` with `y` an inner reference, reached through binders
(`bs`: the body's type-binder bounds with whether each is free of inner references, innermost
first; `vs`: whether each body-bound term variable's annotation is free of inner references), such
that the binder `y - 1` has a non-variable bound, and `Var k` (its annotation clean) has type
`All (TVar z) _` or a type variable `TVar w` (bound clean) bounded by `All (TVar z) _`, with
`TVar z` bound inside the body and `z ≠ y - 1`. -/
def badTypeArg (e : Env) (bs : List (Typ × Bool)) (vs : List Bool) : Term → Bool
  | Var _ => false
  | Abs D b => badTypeArg (EVar e D) bs ((!innerRef bs.length D) :: vs) b
  | TAbs E b => badTypeArg (EBound e E) ((E, !innerRef bs.length E) :: bs) vs b
  | App f a => badTypeArg e bs vs f || badTypeArg e bs vs a
  | TApp (Var k) (TVar y) =>
    1 ≤ y && y < bs.length && nonVarBound (bs[y - 1]?.map Prod.fst) && vs.getD k true &&
    match getTyp 40 e (Var k) with
    | some (All (TVar z) _) => z < bs.length && z != y - 1
    | some (TVar w) =>
      w < bs.length && (bs[w]?.map Prod.snd).getD false &&
      match getBound e w with
      | some (All (TVar z) _) => z < bs.length && z != y - 1
      | _ => false
    | _ => false
  | TApp f _ => badTypeArg e bs vs f

/-- Family 2 (the reduction rewrites a type argument): the body of the redex `TApp (TAbs B body) _`
(in `e`) has no redex and contains a `badTypeArg`. -/
def typeArgBreaks (e : Env) (B : Typ) (body : Term) : Bool :=
  redexFree body && badTypeArg (EBound e B) [] [] body

/-- `t` (in `e`) is a chain of `Abs`/`TAbs` binders around a type redex `TApp (TAbs B body) A`
of family 1 or family 2. -/
def redexUnderBinders (e : Env) : Term → Bool
  | Abs D t => redexUnderBinders (EVar e D) t
  | TAbs E t => redexUnderBinders (EBound e E) t
  | TApp (TAbs B body) A => instantiationBreaks e B body A || typeArgBreaks e B body
  | _ => false

/-- b(x): the closed term is binders around a type redex whose body makes an inner reference
observable (family 1: in the body's type; family 2: as a type argument). -/
def member (x : Input) : Bool := redexUnderBinders .Empty x.t


end SystemF.Claims.tsubst_tvar_over_shift
