import EtnaLean.SystemF.Variants.Sb_tsubst_tvar_no_shift
import EtnaLean.SystemF.Variants.SpecSb_tsubst_tvar_no_shift
import EtnaLean.SystemF.Variants.SpecSf
/-!
# SystemF/tsubst_tvar_no_shift: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred_systemf.py` (ephyra-mono, `experiments/semantic-diff/etna-lean`)
from the blind packet `blind-lean/SYSTEMF/tsubst_tvar_no_shift/` (`Packet/Claim.lean` and `Packet/Pred.lean`). The
packet's `SystemF.Impl` is `SystemF.Sb_tsubst_tvar_no_shift` here (the type checker is part of the code under test:
`Valid` and `member` use the buggy checker). `P` is the property on the buggy code
(`SpecSb_tsubst_tvar_no_shift`), `Pf` the same property on the base code (`SpecSf`, whose input type and
reduct check use the base checker). b is `member`.
-/

namespace SystemF.Claims.tsubst_tvar_no_shift
open SystemF Typ Term Env SystemF.Sb_tsubst_tvar_no_shift SystemF.SpecLibSb_tsubst_tvar_no_shift Etna

structure Input where
  t : Term
  deriving Repr

/-- Only valid inputs are classified (on the buggy type checker). -/
def Valid (x : Input) : Prop := (getTyp 40 .Empty x.t).isSome = true

section
open SystemF.SpecSb_tsubst_tvar_no_shift
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

section
open SystemF.SpecSf
/-- The property P, on the base code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

/-! ## The blind predicate (verbatim) -/

/-- `typScoped ty n`: every type variable of `ty` is bound, either by one of the `All`s of `ty`
itself or by one of `n` enclosing type binders. -/
def typScoped : Typ → Nat → Bool
  | Top, _ => true
  | TVar y, n => y < n
  | Arr a b, n => typScoped a n && typScoped b n
  | All a b, n => typScoped a n && typScoped b (n + 1)

/-- `hasRedex t`: the term contains a β-redex `App (Abs _ _) _` or a type β-redex
`TApp (TAbs _ _) _` somewhere (under any binders). -/
def hasRedex : Term → Bool
  | Var _ => false
  | Abs _ t => hasRedex t
  | App (Abs _ _) _ => true
  | App t1 t2 => hasRedex t1 || hasRedex t2
  | TAbs _ t => hasRedex t
  | TApp (TAbs _ _) _ => true
  | TApp t _ => hasRedex t

/-- `typeHasFreeTVar t`: the type checker assigns the closed term `t` a type that mentions a
type variable not bound anywhere (a dangling de Bruijn index). -/
def typeHasFreeTVar (t : Term) : Bool :=
  match getTyp 40 .Empty t with
  | some ty => !typScoped ty 0
  | none => false

/-- b(x): the closed term has a redex, and the type the checker gives it has a dangling type
variable. -/
def member (x : Input) : Bool := hasRedex x.t && typeHasFreeTVar x.t


end SystemF.Claims.tsubst_tvar_no_shift
