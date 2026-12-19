import EtnaLean.SystemF.Variants.Sb_get_bound_no_shift
import EtnaLean.SystemF.Variants.SpecSb_get_bound_no_shift
import EtnaLean.SystemF.Variants.SpecSf
/-!
# SystemF/get_bound_no_shift: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred_systemf.py` (ephyra-mono, `experiments/semantic-diff/etna-lean`)
from the blind packet `blind-lean/SYSTEMF/get_bound_no_shift/` (`Packet/Claim.lean` and `Packet/Pred.lean`). The
packet's `SystemF.Impl` is `SystemF.Sb_get_bound_no_shift` here (the type checker is part of the code under test:
`Valid` and `member` use the buggy checker). `P` is the property on the buggy code
(`SpecSb_get_bound_no_shift`), `Pf` the same property on the base code (`SpecSf`, whose input type and
reduct check use the base checker). b is `member`.
-/

namespace SystemF.Claims.get_bound_no_shift
open SystemF Typ Term Env SystemF.Sb_get_bound_no_shift SystemF.SpecLibSb_get_bound_no_shift Etna

structure Input where
  t : Term
  deriving Repr

/-- Only valid inputs are classified (on the buggy type checker). -/
def Valid (x : Input) : Prop := (getTyp 40 .Empty x.t).isSome = true

section
open SystemF.SpecSb_get_bound_no_shift
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

section
open SystemF.SpecSf
/-- The property P, on the base code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

/-! ## The blind predicate (verbatim) -/

/-- The type variable `TVar n` (`n` counted at the top of `ty`, incremented under each `All`)
occurs in `ty` at a position of polarity `pos` (`true` = covariant): arrow domains and `All`
bounds flip the polarity, arrow codomains and `All` bodies keep it. -/
def occursAt (pos : Bool) (n : Nat) : Typ → Bool
  | Top => false
  | TVar m => pos && m == n
  | Arr a b => occursAt (!pos) n a || occursAt pos n b
  | All a b => occursAt (!pos) n a || occursAt pos (n + 1) b

/-- `bnd` is an arrow and `a` a quantified type, or `bnd` is quantified and `a` an arrow. -/
def kindClash : Typ → Typ → Bool
  | Arr _ _, All _ _ => true
  | All _ _, Arr _ _ => true
  | _, _ => false

/-- The type `a` is not a type variable. -/
def notTVar : Typ → Bool
  | TVar _ => false
  | _ => true

/-- The result part `e` of the bound `bnd` of a bounded use mentions, in a way that breaks
preservation, the redex's type variable `X` (`TVar n` at the top of `e`) or the type variable `W`
just outside `X` (`TVar (n + 1)`); `a` is the redex argument and `direct` says that no type
abstraction lies between the redex and the bounded use. One of:
- `X` covariantly in `e`, `a` not a type variable;
- `X` contravariantly in `e`, `direct`, `bnd` and `a` of different kinds (`kindClash`);
- `W` covariantly in `e`, `direct`, and `a` a type variable or of the other kind than `bnd`;
- `W` contravariantly in `e`, `a` not a type variable. -/
def resultMentions (direct : Bool) (n : Nat) (bnd a : Typ) (e : Typ) : Bool :=
  (occursAt true n e && notTVar a) ||
  (occursAt false n e && direct && kindClash bnd a) ||
  (occursAt true (n + 1) e && direct && (!notTVar a || kindClash bnd a)) ||
  (occursAt false (n + 1) e && notTVar a)

/-- The redex argument `a`, put into the argument slot of the bound `bnd` (which sits under `j`
type abstractions inside the redex), no longer admits `Y` itself: `a` is a type variable `TVar k`
with `k + j ≥ 1`, or `a` is of the other kind than `bnd` (`kindClash`). -/
def argSlotBreaks (j : Nat) (bnd a : Typ) : Bool :=
  match a with
  | TVar k => 1 ≤ k + j
  | _ => kindClash bnd a

/-- `TAbs bnd (Abs (TVar 0) u)` is a bounded use of the type variable `TVar j` of the bound's scope
(to be replaced by `a`): a type abstraction `Y <: bnd` whose body is `λ y : Y. u`, where `u`
applies `y` through its bound, and either
- the part of `bnd` that becomes `u`'s type mentions `TVar j` or `TVar (j + 1)`
  (`resultMentions`): `bnd = Arr D E` and `u = App (Var 0) v`, with `n = j` in `E`; or
  `bnd = All D E` and `u = TApp (Var 0) C`, with `n = j + 1` in `E`; or
- the argument slot `D` of `bnd` is exactly `TVar j`, the argument is `y` itself
  (`App (Var 0) (Var 0)`) or `Y` itself (`TApp (Var 0) (TVar 0)`), and `argSlotBreaks`. -/
def boundedUseMentions (j : Nat) (a : Typ) : Term → Bool
  | TAbs (Arr d e) (Abs (TVar 0) (App (Var 0) v)) =>
    resultMentions (j == 0) j (Arr d e) a e ||
      (d == TVar j && v == Var 0 && argSlotBreaks j (Arr d e) a)
  | TAbs (All d e) (Abs (TVar 0) (TApp (Var 0) c)) =>
    resultMentions (j == 0) (j + 1) (All d e) a e ||
      (d == TVar j && c == TVar 0 && argSlotBreaks j (All d e) a)
  | _ => false

/-- `b` is, under term and type abstractions, a bounded use (`boundedUseMentions`) of the type
variable `TVar j` of `b`'s scope (`j` grows under each type abstraction passed). -/
def reachesBoundedUse (j : Nat) (a : Typ) : Term → Bool
  | Abs _ t => reachesBoundedUse j a t
  | TAbs bnd t => boundedUseMentions j a (TAbs bnd t) || reachesBoundedUse (j + 1) a t
  | _ => false

/-- `t` is, under term and type abstractions, a type-application redex `TApp (TAbs _ b) a` whose
body `b` reaches a bounded use (`reachesBoundedUse`) of the redex's type variable `X` (`TVar 0`
of `b`'s scope). -/
def redexReachesUse : Term → Bool
  | Abs _ t => redexReachesUse t
  | TAbs _ t => redexReachesUse t
  | TApp (TAbs _ b) a => reachesBoundedUse 0 a b
  | _ => false

/-- b(x): the input is, under abstractions, a type application `(ΛX <: _. b) [A]` whose body `b`
is, under abstractions, `ΛY <: bnd. λ y : Y. y …` (`y` applied, or type-applied, through its
bound `bnd`), and `bnd` mentions `X`, or the type variable just outside `X`, at a position where
`getBound`'s missing shift makes the input's type and the reduct's type disagree
(`boundedUseMentions`). -/
def member (x : Input) : Bool := redexReachesUse x.t


end SystemF.Claims.get_bound_no_shift
