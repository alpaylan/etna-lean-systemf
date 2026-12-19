import EtnaLean.SystemF.Variants.Sb_shift_var_all
import EtnaLean.SystemF.Variants.SpecSb_shift_var_all
import EtnaLean.SystemF.Variants.SpecSf
/-!
# SystemF/shift_var_all: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred_systemf.py` (ephyra-mono, `experiments/semantic-diff/etna-lean`)
from the blind packet `blind-lean/SYSTEMF/shift_var_all/` (`Packet/Claim.lean` and `Packet/Pred.lean`). The
packet's `SystemF.Impl` is `SystemF.Sb_shift_var_all` here (the type checker is part of the code under test:
`Valid` and `member` use the buggy checker). `P` is the property on the buggy code
(`SpecSb_shift_var_all`), `Pf` the same property on the base code (`SpecSf`, whose input type and
reduct check use the base checker). b is `member`.
-/

namespace SystemF.Claims.shift_var_all
open SystemF Typ Term Env SystemF.Sb_shift_var_all SystemF.SpecLibSb_shift_var_all Etna

structure Input where
  t : Term
  deriving Repr

/-- Only valid inputs are classified (on the buggy type checker). -/
def Valid (x : Input) : Prop := (getTyp 40 .Empty x.t).isSome = true

section
open SystemF.SpecSb_shift_var_all
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

section
open SystemF.SpecSf
/-- The property P, on the base code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

/-! ## The blind predicate (verbatim) -/

/-- `topUse t y`: the variable `Var y` occurs in `t` at a position that `pstep` keeps in place
and that is under no `λ` of `t`: reached through `TAbs` bodies, either side of a non-redex
application, the head of a non-redex type application, the body of a type-application redex, or
the argument of an application redex whose body itself has such a use of its own variable. -/
def topUse : Term → Nat → Bool
  | Var x, y => x == y
  | Abs _ _, _ => false
  | App (Abs _ b) a, y => topUse b 0 && topUse a y
  | App t1 t2, y => topUse t1 y || topUse t2 y
  | TAbs _ t, y => topUse t y
  | TApp (TAbs _ t) _, y => topUse t y
  | TApp t _, y => topUse t y

/-- `topChainFixed fuel e fl ty`: in the reduct, `ty` (in environment `e`) still promotes to
`Top`: it is `Top`, or a type variable that is instantiated with `Top` by a type-application
redex, or a persistent type variable whose bound has this property. `fl` lists `e`'s type binders,
innermost first: `none` for a `TAbs` that stays a binder, `some A` for the `TAbs` of a
type-application redex `TApp (TAbs _ _) A`. -/
def topChainFixed : Nat → Env → List (Option Typ) → Typ → Bool
  | 0, _, _, _ => false
  | _ + 1, _, _, Top => true
  | f + 1, e, fl, TVar n =>
    match fl[n]? with
    | some none =>
      match getBound e n with
      | some b => topChainFixed f e fl b
      | none => false
    | some (some Top) => true
    | _ => false
  | _ + 1, _, _, _ => false

/-- `wrongHead forApp c ec fl`: a term variable annotated with `c` (a type living in the
environment `ec`, whose type binders are described by `fl` as in `topChainFixed`) cannot be applied
to a term (`forApp = true`), resp. to a type (`forApp = false`), and this stays so in the reduct: `c` is `Top`;
or `c`, or the end of its chain of type-variable bounds in `ec`, is `All` (for a term application)
or `Arr` (for a type application); or `c`'s bound chain still promotes to `Top` in the reduct
(`topChainFixed`). -/
def wrongHead (forApp : Bool) (c : Typ) (ec : Env) (fl : List (Option Typ)) : Bool :=
  match c with
  | Top => true
  | All _ _ => forApp
  | Arr _ _ => !forApp
  | TVar _ =>
    topChainFixed 40 ec fl c ||
    match promoteTVar 40 ec c with
    | some (All _ _) => forApp
    | some (Arr _ _) => !forApp
    | _ => false

/-- `capturedWrong forApp bs as k`: `k` is a bound variable of the argument (`k < as.length`) and
the binder at index `k + bs.length` of `as ++ bs` (the argument's own term binders, then the
`bs.length` term binders of the redex body above the substituted occurrence; each entry is the
binder's annotation, the environment it lives in, and that environment's type binders as in
`topChainFixed`) has a `wrongHead` annotation. -/
def capturedWrong (forApp : Bool) (bs as : List (Typ × Env × List (Option Typ))) (k : Nat) : Bool :=
  k < as.length && match (as ++ bs)[k + bs.length]? with
    | some (c, ec, fl) => wrongHead forApp c ec fl
    | none => false

/-- `argBad bs e fl as a`: the argument `a` (in environment `e` with type binders `fl`, under its
own term binders `as`, innermost first) contains, at a position `pstep` keeps in place relative to `a`'s binders (as in
`topUse`, but also under `λ`s of `a`), an application `App (Var k) _` or a type application
`TApp (Var k) _` with `capturedWrong`. -/
def argBad (bs : List (Typ × Env × List (Option Typ))) :
    Env → List (Option Typ) → List (Typ × Env × List (Option Typ)) → Term → Bool
  | _, _, _, Var _ => false
  | e, fl, as, Abs ty t => argBad bs (EVar e ty) fl ((ty, e, fl) :: as) t
  | e, fl, as, App (Abs _ b) a => topUse b 0 && argBad bs e fl as a
  | e, fl, as, App (Var k) u => capturedWrong true bs as k || argBad bs e fl as u
  | e, fl, as, App t1 t2 => argBad bs e fl as t1 || argBad bs e fl as t2
  | e, fl, as, TAbs ty t => argBad bs (EBound e ty) (none :: fl) as t
  | e, fl, as, TApp (TAbs ty t) ty' => argBad bs (EBound e ty) (some ty' :: fl) as t
  | _, _, as, TApp (Var k) _ => capturedWrong false bs as k
  | e, fl, as, TApp t _ => argBad bs e fl as t

/-- `bodyBad a ea fla e fl bs b`: the redex body `b` (in environment `e` with type binders `fl`,
under its own term binders `bs`, innermost first, below the redex binder) has, at a position `pstep` keeps in place, an
occurrence of the redex variable (`Var bs.length`) under at least one term binder of `b`
(`bs ≠ []`), and `argBad bs ea fla [] a` holds for the argument `a` (in the redex's environment `ea` with
type binders `fla`). -/
def bodyBad (a : Term) (ea : Env) (fla : List (Option Typ)) :
    Env → List (Option Typ) → List (Typ × Env × List (Option Typ)) → Term → Bool
  | _, _, bs, Var y => y == bs.length && bs.length > 0 && argBad bs ea fla [] a
  | e, fl, bs, Abs ty t => bodyBad a ea fla (EVar e ty) fl ((ty, e, fl) :: bs) t
  | e, fl, bs, App (Abs _ b) a' => topUse b 0 && bodyBad a ea fla e fl bs a'
  | e, fl, bs, App t1 t2 => bodyBad a ea fla e fl bs t1 || bodyBad a ea fla e fl bs t2
  | e, fl, bs, TAbs ty t => bodyBad a ea fla (EBound e ty) (none :: fl) bs t
  | e, fl, bs, TApp (TAbs ty t) ty' => bodyBad a ea fla (EBound e ty) (some ty' :: fl) bs t
  | e, fl, bs, TApp t _ => bodyBad a ea fla e fl bs t

/-- `badSite e fl t`: `t` (in environment `e` with type binders `fl`, as in `topChainFixed`)
contains, at a position whose reduct survives in
`pstep t` (under `Abs`/`TAbs` bodies, either side of a non-redex application, the head of a
non-redex type application, the body of a type-application redex, the body of an application
redex, or the argument of an application redex whose body has a `topUse` of its variable), an
application redex `App (Abs ty b) a` with `bodyBad a e fl (EVar e ty) fl [] b`. -/
def badSite : Env → List (Option Typ) → Term → Bool
  | _, _, Var _ => false
  | e, fl, Abs ty t => badSite (EVar e ty) fl t
  | e, fl, App (Abs ty b) a =>
    bodyBad a e fl (EVar e ty) fl [] b || badSite (EVar e ty) fl b || (topUse b 0 && badSite e fl a)
  | e, fl, App t1 t2 => badSite e fl t1 || badSite e fl t2
  | e, fl, TAbs ty t => badSite (EBound e ty) (none :: fl) t
  | e, fl, TApp (TAbs ty t) a => badSite (EBound e ty) (some a :: fl) t
  | e, fl, TApp t _ => badSite e fl t

/-- b(x): the term contains, at a position whose reduct survives, a β-redex `(λ:T. b) a` whose body
uses its variable under at least one inner `λ` of `b`, and whose argument `a` applies one of its
own bound variables (to a term or to a type) where the binder that the variable's index reaches
once the `λ`s of `b` above the use are also counted is annotated with `Top` or with a type of the
wrong kind (`All` for a term application, `Arr` for a type application), directly or through its
chain of type-variable bounds (`wrongHead`). -/
def member (x : Input) : Bool := badSite .Empty [] x.t


end SystemF.Claims.shift_var_all
