import EtnaLean.SystemF.Variants.Sb_tshift_tvar_all
import EtnaLean.SystemF.Variants.SpecSb_tshift_tvar_all
import EtnaLean.SystemF.Variants.SpecSf
/-!
# SystemF/tshift_tvar_all: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred_systemf.py` (ephyra-mono, `experiments/semantic-diff/etna-lean`)
from the blind packet `blind-lean/SYSTEMF/tshift_tvar_all/` (`Packet/Claim.lean` and `Packet/Pred.lean`). The
packet's `SystemF.Impl` is `SystemF.Sb_tshift_tvar_all` here (the type checker is part of the code under test:
`Valid` and `member` use the buggy checker). `P` is the property on the buggy code
(`SpecSb_tshift_tvar_all`), `Pf` the same property on the base code (`SpecSf`, whose input type and
reduct check use the base checker). b is `member`.
-/

namespace SystemF.Claims.tshift_tvar_all
open SystemF Typ Term Env SystemF.Sb_tshift_tvar_all SystemF.SpecLibSb_tshift_tvar_all Etna

structure Input where
  t : Term
  deriving Repr

/-- Only valid inputs are classified (on the buggy type checker). -/
def Valid (x : Input) : Prop := (getTyp 40 .Empty x.t).isSome = true

section
open SystemF.SpecSb_tshift_tvar_all
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

section
open SystemF.SpecSf
/-- The property P, on the base code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

/-! ## The blind predicate (verbatim) -/

/-- The head constructor of a type: 0 `Top`, 1 `TVar`, 2 `Arr`, 3 `All`. -/
def typHead : Typ → Nat
  | Top => 0
  | TVar _ => 1
  | Arr _ _ => 2
  | All _ _ => 3

/-- By head constructors alone, a type with the head of `d` (not a type variable) is never a
subtype of one with the head of `s` (`s ≠ Top`): `d` is `Top`, or `s` is a type variable, or the
heads differ. -/
def headNotSub (d s : Typ) : Bool :=
  typHead d != 1 && typHead s != 0 && (typHead d == 0 || typHead s == 1 || typHead d != typHead s)

/-- The `i`-th element of a list of types, if any. -/
def nthTyp : List Typ → Nat → Option Typ
  | [], _ => none
  | b :: _, 0 => some b
  | _ :: bs, i + 1 => nthTyp bs i

/-- The bound that the quantifier `All u (TVar 0)` of a variable's annotation stands for, as seen
from inside the redex: `u` itself if it is not a type variable; for `u = TVar k`, the bound of the
`k`-th enclosing `TAbs` (`bs`, innermost first), provided the type argument `s` is not `TVar k`. -/
def annotBound (bs : List Typ) (u s : Typ) : Option Typ :=
  match u with
  | TVar k => if s == TVar k then none else nthTyp bs k
  | _ => some u

/-- `body` is a chain of `Abs`/`TAbs` binders ending in the term variable that is `n` binders
above `body` (`n` counts `Abs` only), or in a type application `TApp (Var n') r` of it. `outer`
is the bound that the variable's type ends up compared against: if the chain has a `TAbs`, the
bound of its first (outermost) `TAbs`; otherwise `outer` as given (from `annotBound`) for a bare
variable, and `r` (not a type variable) for a type application. The chain holds if
`headNotSub outer s`. `seen` records that the outermost `TAbs` has been passed. -/
def binderChainRefs (s : Typ) : Bool → Option Typ → Nat → Term → Bool
  | seen, outer, n, Abs _ b => binderChainRefs s seen outer (n + 1) b
  | false, _, n, TAbs d b => binderChainRefs s true (some d) n b
  | true, outer, n, TAbs _ b => binderChainRefs s true outer n b
  | _, some outer, n, Var j => j == n && headNotSub outer s
  | false, _, n, TApp (Var j) r => j == n && headNotSub r s
  | true, some outer, n, TApp (Var j) _ => j == n && headNotSub outer s
  | _, _, _, _ => false

/-- `t` is a chain of `Abs` binders around either a type-application redex `TApp (TAbs _ body) S`,
whose `body` is as in `binderChainRefs` for `S` and ends in the term variable that is `n` binders
above `t` (counting only `t`'s own `Abs` binders), or such a redex with body that bare variable,
applied to a further type `r` (not a type variable) with `headNotSub r S`. The variable's
annotation is `All u (TVar 0)`; `bs` are the bounds of the `TAbs` binders enclosing `t`, innermost
first. -/
def absChainToTyRedex (bs : List Typ) (u : Typ) : Nat → Term → Bool
  | n, Abs _ t => absChainToTyRedex bs u (n + 1) t
  | n, TApp (TAbs _ body) s => binderChainRefs s false (annotBound bs u s) n body
  | n, TApp (TApp (TAbs _ (Var j)) s) r => j == n && headNotSub r s
  | _, _ => false

/-- Family A: `t` is a chain of `Abs`/`TAbs` binders containing `Abs (All u (TVar 0)) t'`, where
`t'` is a chain of `Abs` binders around a type-application redex whose body reads that variable as
in `absChainToTyRedex`. `bs` are the bounds of the enclosing `TAbs` binders, innermost first. -/
def famA : List Typ → Term → Bool
  | bs, Abs ty t =>
    (match ty with
     | All u (TVar 0) => absChainToTyRedex bs u 0 t
     | _ => false) || famA bs t
  | bs, TAbs d t => famA (d :: bs) t
  | _, _ => false

/-- `b` is `Top` or a quantified type (not an arrow, not a type variable). -/
def notArrNorTVar : Typ → Bool
  | Top => true
  | All _ _ => true
  | _ => false

/-- `b` is `Top` or an arrow (not a quantified type, not a type variable). -/
def notAllNorTVar : Typ → Bool
  | Top => true
  | Arr _ _ => true
  | _ => false

/-- Follow type-variable bounds: the bound at position `i` of `bs` (the bounds of enclosing `TAbs`
binders, innermost first); if it is `TVar j`, the bound at position `i + 1 + j`, and so on (at most
`fuel` steps). The first bound that is not a type variable, if any. -/
def chaseBound : Nat → List Typ → Nat → Option Typ
  | 0, _, _ => none
  | fuel + 1, bs, i =>
    match nthTyp bs i with
    | some (TVar j) => chaseBound fuel bs (i + 1 + j)
    | some b => some b
    | none => none

/-- The bound that a use of the shifted variable meets: position `i` of `ap ++ fo`, where `ap` are
the `TAbs` bounds on the path inside the argument (they must not be type variables there) and `fo`
the bounds of the function body's and the outer `TAbs` binders (type variables there are
followed with `chaseBound`). -/
def usedBound (ap fo : List Typ) (i : Nat) : Option Typ :=
  if i < ap.length then
    match nthTyp ap i with
    | some (TVar _) => none
    | b => b
  else chaseBound fo.length fo (i - ap.length)

/-- Inside the argument of a β-redex: `t` contains, along a path of `Abs`, `TAbs`, and non-redex
`App`/`TApp` nodes, a type abstraction `TAbs _ (Abs (TVar 0) u)` where `u` is `App (Var 0) _`
(resp. `TApp (Var 0) _`) and the bound `usedBound ap fo (k - 1)` is `Top` or a quantified type
(resp. `Top` or an arrow). `ap` collects the path's own `TAbs` bounds, innermost first. -/
def argHasBoundUse (k : Nat) (fo : List Typ) : List Typ → Term → Bool
  | ap, TAbs c t =>
    (match t with
     | Abs (TVar 0) (App (Var 0) _) =>
       match usedBound ap fo (k - 1) with
       | some b => notArrNorTVar b
       | none => false
     | Abs (TVar 0) (TApp (Var 0) _) =>
       match usedBound ap fo (k - 1) with
       | some b => notAllNorTVar b
       | none => false
     | _ => false) || argHasBoundUse k fo (c :: ap) t
  | ap, Abs _ t => argHasBoundUse k fo ap t
  | _, App (Abs _ _) _ => false
  | ap, App t1 t2 => argHasBoundUse k fo ap t1 || argHasBoundUse k fo ap t2
  | _, TApp (TAbs _ _) _ => false
  | ap, TApp t _ => argHasBoundUse k fo ap t
  | _, Var _ => false

/-- The function body `f` of a β-redex `App (Abs _ f) arg`: along a path of `Abs`, `TAbs` and
non-redex `App`/`TApp` nodes of `f`, an occurrence of the β-bound variable under `k ≥ 1` `TAbs`
of `f`; then `arg` has a bound use as in `argHasBoundUse k`. `n` counts the `Abs` of `f` passed so
far, `k` its `TAbs`; `bs` are the bounds of those `TAbs` followed by the outer ones, innermost
first. -/
def bodyThenArg (arg : Term) : Nat → Nat → List Typ → Term → Bool
  | n, k, bs, Abs _ f => bodyThenArg arg (n + 1) k bs f
  | n, k, bs, TAbs b f => bodyThenArg arg n (k + 1) (b :: bs) f
  | _, _, _, App (Abs _ _) _ => false
  | n, k, bs, App f1 f2 => bodyThenArg arg n k bs f1 || bodyThenArg arg n k bs f2
  | _, _, _, TApp (TAbs _ _) _ => false
  | n, k, bs, TApp f _ => bodyThenArg arg n k bs f
  | n, k, bs, Var j => j == n && k > 0 && argHasBoundUse k bs [] arg

/-- Family B: along a path of `Abs`, `TAbs` and non-redex `App`/`TApp` nodes, `t` contains a
β-redex `App (Abs _ f) arg` as in `bodyThenArg`. `bs` are the bounds of the enclosing `TAbs`
binders, innermost first. -/
def famB : List Typ → Term → Bool
  | bs, Abs _ t => famB bs t
  | bs, TAbs d t => famB (d :: bs) t
  | bs, App (Abs _ f) arg => bodyThenArg arg 0 0 bs f
  | bs, App t1 t2 => famB bs t1 || famB bs t2
  | _, TApp (TAbs _ _) _ => false
  | bs, TApp t _ => famB bs t
  | _, Var _ => false

/-- Family C: `t` is a chain of `Abs`/`TAbs` binders around
`TApp (TAbs (All _ (TVar 0)) (Abs (TVar 0) (TApp (Var 0) r))) (All _ (TVar 0))` with `r` `Top` or
an arrow: a variable typed by a type variable whose bound is quantified, instantiated at `r`. -/
def famC : Term → Bool
  | Abs _ t => famC t
  | TAbs _ t => famC t
  | TApp (TAbs (All _ (TVar 0)) (Abs (TVar 0) (TApp (Var 0) r))) (All _ (TVar 0)) =>
    notAllNorTVar r
  | _ => false

/-- b(x). -/
def member (x : Input) : Bool := famA [] x.t || famB [] x.t || famC x.t


end SystemF.Claims.tshift_tvar_all
