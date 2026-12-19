import EtnaLean.SystemF.Variants.Sb_subst_tabs_no_shift
import EtnaLean.SystemF.Variants.SpecSb_subst_tabs_no_shift
import EtnaLean.SystemF.Variants.SpecSf
/-!
# SystemF/subst_tabs_no_shift: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred_systemf.py` (ephyra-mono, `experiments/semantic-diff/etna-lean`)
from the blind packet `blind-lean/SYSTEMF/subst_tabs_no_shift/` (`Packet/Claim.lean` and `Packet/Pred.lean`). The
packet's `SystemF.Impl` is `SystemF.Sb_subst_tabs_no_shift` here (the type checker is part of the code under test:
`Valid` and `member` use the buggy checker). `P` is the property on the buggy code
(`SpecSb_subst_tabs_no_shift`), `Pf` the same property on the base code (`SpecSf`, whose input type and
reduct check use the base checker). b is `member`.
-/

namespace SystemF.Claims.subst_tabs_no_shift
open SystemF Typ Term Env SystemF.Sb_subst_tabs_no_shift SystemF.SpecLibSb_subst_tabs_no_shift Etna

structure Input where
  t : Term
  deriving Repr

/-- Only valid inputs are classified (on the buggy type checker). -/
def Valid (x : Input) : Prop := (getTyp 40 .Empty x.t).isSome = true

section
open SystemF.SpecSb_subst_tabs_no_shift
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

section
open SystemF.SpecSf
/-- The property P, on the base code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

/-! ## The blind predicate (verbatim) -/

/-- `body` is a chain of binders (`Abs` / `TAbs`) ending in the term variable bound just outside
the chain (index = number of `Abs` in the chain), and the chain has more than `i` `TAbs` binders.
`abs` / `tabs` count the `Abs` / `TAbs` binders passed so far. -/
def chainReturnsVar (i : Nat) : Term → Nat → Nat → Bool
  | Var j, abs, tabs => j == abs && i < tabs
  | Abs _ t, abs, tabs => chainReturnsVar i t (abs + 1) tabs
  | TAbs _ t, abs, tabs => chainReturnsVar i t abs (tabs + 1)
  | _, _, _ => false

/-- The argument `arg` is a (type) abstraction whose annotation (bound) is the free type variable
`TVar i`, and the redex's parameter annotation `A` has the same head (`Arr` / `All`). Returns that
`i`. -/
def headTVar : Typ → Term → Option Nat
  | Arr _ _, Abs (TVar i) _ => some i
  | All _ _, TAbs (TVar i) _ => some i
  | _, _ => none

/-- The redex `App (Abs A body) arg`: `body` returns its bound variable from under more than `i`
type binders, and `arg`'s leading annotation is the type variable `TVar i` of the redex's context
(so that type variable would be captured by one of those binders). -/
def capturingRedex : Term → Bool
  | App (Abs A body) arg =>
    match headTVar A arg with
    | some i => chainReturnsVar i body 0 0
    | none => false
  | _ => false

/-- Below a spine from the root of binders `Abs` / `TAbs` and type-application redexes
`TApp (TAbs _ ·) _` (entered at the type abstraction's body), the term is a `capturingRedex`. -/
def underBinders : Term → Bool
  | Abs _ t => underBinders t
  | TAbs _ t => underBinders t
  | TApp (TAbs _ t) _ => underBinders t
  | t => capturingRedex t

/-- b(x). -/
def member (x : Input) : Bool := underBinders x.t


end SystemF.Claims.subst_tabs_no_shift
