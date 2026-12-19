import EtnaLean.SystemF.Variants.Sb_subst_abs_no_incr
import EtnaLean.SystemF.Variants.SpecSb_subst_abs_no_incr
import EtnaLean.SystemF.Variants.SpecSf
/-!
# SystemF/subst_abs_no_incr: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred_systemf.py` (ephyra-mono, `experiments/semantic-diff/etna-lean`)
from the blind packet `blind-lean/SYSTEMF/subst_abs_no_incr/` (`Packet/Claim.lean` and `Packet/Pred.lean`). The
packet's `SystemF.Impl` is `SystemF.Sb_subst_abs_no_incr` here (the type checker is part of the code under test:
`Valid` and `member` use the buggy checker). `P` is the property on the buggy code
(`SpecSb_subst_abs_no_incr`), `Pf` the same property on the base code (`SpecSf`, whose input type and
reduct check use the base checker). b is `member`.
-/

namespace SystemF.Claims.subst_abs_no_incr
open SystemF Typ Term Env SystemF.Sb_subst_abs_no_incr SystemF.SpecLibSb_subst_abs_no_incr Etna

structure Input where
  t : Term
  deriving Repr

/-- Only valid inputs are classified (on the buggy type checker). -/
def Valid (x : Input) : Prop := (getTyp 40 .Empty x.t).isSome = true

section
open SystemF.SpecSb_subst_abs_no_incr
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

section
open SystemF.SpecSf
/-- The property P, on the base code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

/-! ## The blind predicate (verbatim) -/

/-- The term contains no β-redex `App (Abs _ _) _` and no type redex `TApp (TAbs _ _) _`. -/
def redexFree : Term → Bool
  | Var _ => true
  | Abs _ t => redexFree t
  | App (Abs _ _) _ => false
  | App t1 t2 => redexFree t1 && redexFree t2
  | TAbs _ t => redexFree t
  | TApp (TAbs _ _) _ => false
  | TApp t _ => redexFree t

/-- Every type variable of the type is bound inside it (indices below `n`, raised under `All`). -/
def typClosedBelow (n : Nat) : Typ → Bool
  | Top => true
  | TVar y => y < n
  | Arr a b => typClosedBelow n a && typClosedBelow n b
  | All a b => typClosedBelow n a && typClosedBelow (n + 1) b

/-- The type of the redex argument `arg` (in the redex's environment `eR`), when `arg` is
redex-free and its type does not change under the redex body's type abstractions (`m` of them on
the way to the position: none, or the type has no free type variable). -/
def argTyp (eR : Env) (arg : Term) (m : Nat) : Option Typ :=
  if redexFree arg then
    (getTyp 40 eR arg).bind fun A => if m = 0 || typClosedBelow 0 A then some A else none
  else none

/-- Inside the body of the redex `App (Abs T body) arg`, at a position with environment `e`
(input binders walked, `T` included) below `a` abstractions and `m` type abstractions of the body,
the type of the entity that the variable `Var h` stands for after reduction, if known: the
argument for `h = 0`; for `1 ≤ h ≤ a` (a variable bound inside the redex) the binder one further
in, `h - 1`; for `h > a` the variable's own binder. -/
def reboundTyp (e eR : Env) (arg : Term) (a m h : Nat) : Option Typ :=
  match h with
  | 0 => argTyp eR arg m
  | h' + 1 => if h ≤ a then getVar e h' else getVar e h

/-- The promotion of an optional type (with the type checker's fuel `1000`). -/
def promoted (e : Env) (ty : Option Typ) : Option Typ :=
  ty.bind (promoteTVar 1000 e)

/-- The head constructor is right, possibly up to a shift of type variables: like
`promoted e (reboundTyp …)`, except that for `h = 0` it is the promotion of the redex-free
argument's type in the redex's environment `eR` even under type abstractions of the body (those
shift its type variables, which keeps its promotion's head constructor). -/
def reboundHead (e eR : Env) (arg : Term) (a m h : Nat) : Option Typ :=
  match h with
  | 0 => if redexFree arg then promoted eR (getTyp 40 eR arg) else none
  | _ + 1 => promoted e (reboundTyp e eR arg a m h)

/-- Somewhere in the redex body, at a position kept in place by reduction (not inside an inner
redex), a variable bound inside the redex below an abstraction (`1 ≤ a`, `h ≤ a`) is applied, and
with the `reboundTyp` of the variables involved the application does not type: the head's promoted
type is not an arrow (resp. a quantified type), or a variable argument (resp. the type argument) is
not a subtype of its domain (resp. bound). `e`: environment at the position; `eR`: the redex's
environment; `a`, `m`: abstractions and type abstractions between the redex binder and the
position. -/
def headMisuse (e eR : Env) (arg : Term) (a m : Nat) : Term → Bool
  | Var _ => false
  | Abs u t => headMisuse (EVar e u) eR arg (a + 1) m t
  | TAbs u t => headMisuse (EBound e u) eR arg a (m + 1) t
  | App (Abs _ _) _ => false
  | App (Var h) u =>
    (1 ≤ a && h ≤ a &&
      match reboundHead e eR arg a m h with
      | some (Arr _ _) =>
        match promoted e (reboundTyp e eR arg a m h), u with
        | some (Arr dom _), Var h2 =>
          match reboundTyp e eR arg a m h2 with
          | some B => !subCheck 1000 e B dom
          | none => false
        | _, _ => false
      | some _ => true
      | none => false) || headMisuse e eR arg a m u
  | App t1 t2 => headMisuse e eR arg a m t1 || headMisuse e eR arg a m t2
  | TApp (TAbs _ _) _ => false
  | TApp (Var h) ty =>
    1 ≤ a && h ≤ a &&
      match reboundHead e eR arg a m h with
      | some (All _ _) =>
        match promoted e (reboundTyp e eR arg a m h) with
        | some (All bound _) => !subCheck 1000 e ty bound
        | _ => false
      | some _ => true
      | none => false
  | TApp t _ => headMisuse e eR arg a m t

/-- At a position kept in place by reduction (environment `e`), there is a β-redex whose body
satisfies `headMisuse`: the reduct is ill-typed wherever it sits. -/
def illTypedRedex (e : Env) : Term → Bool
  | Var _ => false
  | Abs ty t => illTypedRedex (EVar e ty) t
  | TAbs ty t => illTypedRedex (EBound e ty) t
  | App (Abs T body) arg => headMisuse (EVar e T) e arg 0 0 body
  | App t1 t2 => illTypedRedex e t1 || illTypedRedex e t2
  | TApp (TAbs _ _) _ => false
  | TApp t _ => illTypedRedex e t

/-- At a chain leaf whose head variable is bound inside the redex (`misbound`), the type `got` it
has after reduction is not a subtype (in the type-variable environment `te`) of its type `want` in
the input. -/
def leafMisbinds (te : Env) (want : Option Typ) (misbound : Bool) (got : Option Typ) : Bool :=
  misbound &&
    match got, want with
    | some g, some w => !subCheck 1000 te g w
    | _, _ => false

/-- After reduction, the result type of applying (what `Var h` stands for, see `reboundTyp`) to a
term, when it types: the codomain of its promoted arrow type, exactly, or via `reboundHead` when that
codomain has no free type variable (so the body's type abstractions do not shift it). -/
def reboundAppResult (e eR : Env) (arg : Term) (a m h : Nat) : Option Typ :=
  match promoted e (reboundTyp e eR arg a m h) with
  | some (Arr _ r) => some r
  | _ =>
    match reboundHead e eR arg a m h with
    | some (Arr _ r) => if typClosedBelow 0 r then some r else none
    | _ => none

/-- After reduction, the result type of applying (what `Var h` stands for) to a type, when it types:
the body of its promoted quantified type (via `reboundHead`), provided that body has no free type
variable (so instantiating or shifting it leaves it unchanged). -/
def reboundTAppResult (e eR : Env) (arg : Term) (a m h : Nat) : Option Typ :=
  match reboundHead e eR arg a m h with
  | some (All _ r) => if typClosedBelow 0 r then some r else none
  | _ => none

/-- The redex body is a chain of `Abs` / `TAbs` binders ending in a leaf `L` headed by a variable
`Var h` bound inside the redex below at least one abstraction (`1 ≤ a`, `h ≤ a`): `L = Var h`,
`App (Var h) u` or `TApp (Var h) ty`; and the type `L` has after reduction (from `reboundTyp`,
`reboundAppResult`, `reboundTAppResult`) is not a subtype of the type of `L` in the input.
`e`: environment at the position (redex binder included); `te`: the type-variable bounds only;
`eR`: the redex's environment; `a`, `m`: abstractions and type abstractions in the chain. -/
def chainMisbinds (e te eR : Env) (arg : Term) (a m : Nat) : Term → Bool
  | Abs u t => chainMisbinds (EVar e u) te eR arg (a + 1) m t
  | TAbs u t => chainMisbinds (EBound e u) (EBound te u) eR arg a (m + 1) t
  | Var h => leafMisbinds te (getTyp 40 e (Var h)) (1 ≤ a && h ≤ a) (reboundTyp e eR arg a m h)
  | App (Var h) u =>
    leafMisbinds te (getTyp 40 e (App (Var h) u)) (1 ≤ a && h ≤ a) (reboundAppResult e eR arg a m h)
  | TApp (Var h) ty =>
    leafMisbinds te (getTyp 40 e (TApp (Var h) ty)) (1 ≤ a && h ≤ a)
      (reboundTAppResult e eR arg a m h)
  | _ => false

/-- Under a spine of `Abs` / `TAbs` binders (environment `e`; `te`: the spine's type-abstraction
bounds only), the term is a β-redex whose body satisfies `chainMisbinds`: the reduct has a type
that is not a subtype of the input's. -/
def spineChainRedex (e te : Env) : Term → Bool
  | Abs ty t => spineChainRedex (EVar e ty) te t
  | TAbs ty t => spineChainRedex (EBound e ty) (EBound te ty) t
  | App (Abs T body) arg => chainMisbinds (EVar e T) te e arg 0 0 body
  | _ => false

/-- b(x): reduction substitutes for the wrong variable under an abstraction inside a β-redex (a
variable bound inside the redex is resolved one binder further in), and this provably breaks the
type: either (a) such a variable is applied while the type one binder further in cannot be applied
that way (ill-typed reduct), or (b) the redex sits under binders only and its body is a binder
chain ending in such a variable whose new type is not a subtype of its old one. -/
def member (x : Input) : Bool :=
  illTypedRedex .Empty x.t || spineChainRedex .Empty .Empty x.t


end SystemF.Claims.subst_abs_no_incr
