import EtnaLean.SystemF.Variants.Sb_tsubst_tvar_flip
import EtnaLean.SystemF.Variants.SpecSb_tsubst_tvar_flip
import EtnaLean.SystemF.Variants.SpecSf
/-!
# SystemF/tsubst_tvar_flip: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred_systemf.py` (ephyra-mono, `experiments/semantic-diff/etna-lean`)
from the blind packet `blind-lean/SYSTEMF/tsubst_tvar_flip/` (`Packet/Claim.lean` and `Packet/Pred.lean`). The
packet's `SystemF.Impl` is `SystemF.Sb_tsubst_tvar_flip` here (the type checker is part of the code under test:
`Valid` and `member` use the buggy checker). `P` is the property on the buggy code
(`SpecSb_tsubst_tvar_flip`), `Pf` the same property on the base code (`SpecSf`, whose input type and
reduct check use the base checker). b is `member`.
-/

namespace SystemF.Claims.tsubst_tvar_flip
open SystemF Typ Term Env SystemF.Sb_tsubst_tvar_flip SystemF.SpecLibSb_tsubst_tvar_flip Etna

structure Input where
  t : Term
  deriving Repr

/-- Only valid inputs are classified (on the buggy type checker). -/
def Valid (x : Input) : Prop := (getTyp 40 .Empty x.t).isSome = true

section
open SystemF.SpecSb_tsubst_tvar_flip
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

section
open SystemF.SpecSf
/-- The property P, on the base code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

/-! ## The blind predicate (verbatim) -/

/-- The term contains a redex: an application `App (Abs _ _) _` or a type application
`TApp (TAbs _ _) _` somewhere in it. -/
def hasRedex : Term → Bool
  | Var _ => false
  | Abs _ t => hasRedex t
  | TAbs _ t => hasRedex t
  | App (Abs _ _) _ => true
  | App t1 t2 => hasRedex t1 || hasRedex t2
  | TApp (TAbs _ _) _ => true
  | TApp t _ => hasRedex t

/-- The number of redexes (`App (Abs _ _) _` and `TApp (TAbs _ _) _` nodes) in the term. -/
def redexCount : Term → Nat
  | Var _ => 0
  | Abs _ t => redexCount t
  | TAbs _ t => redexCount t
  | App (Abs _ b) a => 1 + redexCount b + redexCount a
  | App t1 t2 => redexCount t1 + redexCount t2
  | TApp (TAbs _ b) _ => 1 + redexCount b
  | TApp t _ => redexCount t

/-- The type mentions a type variable that is not bound when `k` type variables are in scope
outside it: some `TVar y` under `d` enclosing `All`s of the type has `y ≥ k + d`. -/
def typMentionsUnbound (k : Nat) : Typ → Bool
  | Top => false
  | TVar y => decide (k ≤ y)
  | Arr ty1 ty2 => typMentionsUnbound k ty1 || typMentionsUnbound k ty2
  | All ty1 ty2 => typMentionsUnbound k ty1 || typMentionsUnbound (k + 1) ty2

/-- The type checker accepts the closed term and the type it assigns mentions a type variable that
no binder binds (an index escaping its scope). -/
def checkerTypeEscapes (t : Term) : Bool :=
  match getTyp 40 .Empty t with
  | some ty => typMentionsUnbound 0 ty
  | none => false

/-- The type mentions the type variable that has index `k` outside it: some `TVar y` under `d`
enclosing `All`s of the type has `y = k + d`. -/
def typMentionsIndex (k : Nat) : Typ → Bool
  | Top => false
  | TVar y => decide (y = k)
  | Arr ty1 ty2 => typMentionsIndex k ty1 || typMentionsIndex k ty2
  | All ty1 ty2 => typMentionsIndex k ty1 || typMentionsIndex (k + 1) ty2

/-- Some type annotation of the term (an `Abs` type, a `TAbs` bound or a `TApp` argument) mentions
the type variable that has index `k` outside the term (index `k + d` under `d` enclosing `TAbs`s
and `All`s). -/
def annotMentionsIndex (k : Nat) : Term → Bool
  | Var _ => false
  | Abs ty t => typMentionsIndex k ty || annotMentionsIndex k t
  | App t1 t2 => annotMentionsIndex k t1 || annotMentionsIndex k t2
  | TAbs ty t => typMentionsIndex k ty || annotMentionsIndex (k + 1) t
  | TApp t ty => annotMentionsIndex k t || typMentionsIndex k ty

/-- With `n` type variables in scope (the `TAbs` binders above), the term contains a type
application redex `TApp (TAbs _ body) _` under at least one `TAbs` whose `body` has an annotation
mentioning the outermost type variable of the whole input (index `n` at the top of `body`). -/
def polyRedexMentionsOutermost (n : Nat) : Term → Bool
  | Var _ => false
  | Abs _ t => polyRedexMentionsOutermost n t
  | TAbs _ t => polyRedexMentionsOutermost (n + 1) t
  | App t1 t2 => polyRedexMentionsOutermost n t1 || polyRedexMentionsOutermost n t2
  | TApp (TAbs _ body) _ =>
    (decide (0 < n) && annotMentionsIndex n body) || polyRedexMentionsOutermost (n + 1) body
  | TApp t _ => polyRedexMentionsOutermost n t

/-- b(x): (1) the input has a redex and the checker's type for it has an escaping type variable,
or (2) the input's only redex is a type application under a `TAbs` whose body has an annotation
mentioning the input's outermost type variable. -/
def member (x : Input) : Bool :=
  (hasRedex x.t && checkerTypeEscapes x.t) ||
  (redexCount x.t == 1 && polyRedexMentionsOutermost 0 x.t)


end SystemF.Claims.tsubst_tvar_flip
