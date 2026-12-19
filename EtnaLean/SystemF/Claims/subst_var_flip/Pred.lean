import EtnaLean.SystemF.Variants.Sb_subst_var_flip
import EtnaLean.SystemF.Variants.SpecSb_subst_var_flip
import EtnaLean.SystemF.Variants.SpecSf
/-!
# SystemF/subst_var_flip: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred_systemf.py` (ephyra-mono, `experiments/semantic-diff/etna-lean`)
from the blind packet `blind-lean/SYSTEMF/subst_var_flip/` (`Packet/Claim.lean` and `Packet/Pred.lean`). The
packet's `SystemF.Impl` is `SystemF.Sb_subst_var_flip` here (the type checker is part of the code under test:
`Valid` and `member` use the buggy checker). `P` is the property on the buggy code
(`SpecSb_subst_var_flip`), `Pf` the same property on the base code (`SpecSf`, whose input type and
reduct check use the base checker). b is `member`.
-/

namespace SystemF.Claims.subst_var_flip
open SystemF Typ Term Env SystemF.Sb_subst_var_flip SystemF.SpecLibSb_subst_var_flip Etna

structure Input where
  t : Term
  deriving Repr

/-- Only valid inputs are classified (on the buggy type checker). -/
def Valid (x : Input) : Prop := (getTyp 40 .Empty x.t).isSome = true

section
open SystemF.SpecSb_subst_var_flip
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

section
open SystemF.SpecSf
/-- The property P, on the base code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

/-! ## The blind predicate (verbatim) -/

/-- `t` has an occurrence of the term variable with de Bruijn index `i` (at the root of `t`)
whose path from the root crosses only `Abs`/`TAbs` binders, either side of a non-redex
application and the function of a type application: never a β-redex `App (Abs _ _) _`. -/
def usesParam (i : Nat) : Term → Bool
  | Var y => y == i
  | Abs _ b => usesParam (i + 1) b
  | App (Abs _ _) _ => false
  | App f a => usesParam i f || usesParam i a
  | TAbs _ b => usesParam i b
  | TApp f _ => usesParam i f

/-- Below a path with `m` λs, `p` of them plain (`outerRedex`: the outermost λ of the path is a
redex λ), `t` has an occurrence `Var y` with `p ≤ y < m` (and `p < y` if `outerRedex`), reached
by a path that enters a redex argument only when the redex body satisfies `usesParam 0`. -/
def outruns (m p : Nat) (outerRedex : Bool) : Term → Bool
  | Var y => y < m && p ≤ y && (p < y || !outerRedex)
  | Abs _ b => outruns (m + 1) (p + 1) outerRedex b
  | App (Abs _ b) a =>
    outruns (m + 1) p (outerRedex || m == 0) b || (usesParam 0 b && outruns m p outerRedex a)
  | App f a => outruns m p outerRedex f || outruns m p outerRedex a
  | TAbs _ b => outruns m p outerRedex b
  | TApp f _ => outruns m p outerRedex f

/-- b(x): some term-variable occurrence of `x.t` outruns the λs that survive one step. -/
def member (x : Input) : Bool := outruns 0 0 false x.t


end SystemF.Claims.subst_var_flip
