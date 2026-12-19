import EtnaLean.SystemF.Variants.Sb_subst_var_no_decr
import EtnaLean.SystemF.Variants.SpecSb_subst_var_no_decr
import EtnaLean.SystemF.Variants.SpecSf
/-!
# SystemF/subst_var_no_decr: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred_systemf.py` (ephyra-mono, `experiments/semantic-diff/etna-lean`)
from the blind packet `blind-lean/SYSTEMF/subst_var_no_decr/` (`Packet/Claim.lean` and `Packet/Pred.lean`). The
packet's `SystemF.Impl` is `SystemF.Sb_subst_var_no_decr` here (the type checker is part of the code under test:
`Valid` and `member` use the buggy checker). `P` is the property on the buggy code
(`SpecSb_subst_var_no_decr`), `Pf` the same property on the base code (`SpecSf`, whose input type and
reduct check use the base checker). b is `member`.
-/

namespace SystemF.Claims.subst_var_no_decr
open SystemF Typ Term Env SystemF.Sb_subst_var_no_decr SystemF.SpecLibSb_subst_var_no_decr Etna

structure Input where
  t : Term
  deriving Repr

/-- Only valid inputs are classified (on the buggy type checker). -/
def Valid (x : Input) : Prop := (getTyp 40 .Empty x.t).isSome = true

section
open SystemF.SpecSb_subst_var_no_decr
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

section
open SystemF.SpecSf
/-- The property P, on the base code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

/-! ## The blind predicate (verbatim) -/

/-- `usesBoundVar x t`: `t` has an occurrence `Var x` sitting under exactly `x` term binders
of `t` (so it refers to the binder just outside `t`), on a path that goes through no β-redex
`App (Abs _ _) _` (type redexes `TApp (TAbs _ _) _` may be on the path). -/
def usesBoundVar : Nat → Term → Bool
  | x, Var y => y == x
  | _, App (Abs _ _) _ => false
  | x, Abs _ b => usesBoundVar (x + 1) b
  | x, App a b => usesBoundVar x a || usesBoundVar x b
  | x, TAbs _ b => usesBoundVar x b
  | x, TApp t _ => usesBoundVar x t

/-- `escapesScope k t`, where `k` counts the λ's above `t` that are not β-redex functions:
`t` has an occurrence `Var y` whose index `y` is at least `k` plus the number of λ's above it
inside `t` that are not β-redex functions. The occurrence is reached without entering the
argument `a` of a β-redex `App (Abs _ b) a`, except when `usesBoundVar 0 b` (then `a` is
searched at the same `k`). Entering the body of a β-redex while `k = 0` raises `k` to `1`, so the
occurrence's index never equals the number of non-redex λ's above it inside that redex body. -/
def escapesScope : Nat → Term → Bool
  | k, Var y => k ≤ y
  | k, App (Abs _ b) a => escapesScope (max k 1) b || (usesBoundVar 0 b && escapesScope k a)
  | k, Abs _ b => escapesScope (k + 1) b
  | k, App a b => escapesScope k a || escapesScope k b
  | k, TAbs _ b => escapesScope k b
  | k, TApp t _ => escapesScope k t

/-- b(x): some term-variable occurrence of `x.t` escapes the scope of the λ-binders that are not
β-redex functions (`escapesScope 0`): its index counts a β-redex λ above it as a binder, and
there are not enough other λ's above it to keep it in scope once those redex λ's are gone. -/
def member (x : Input) : Bool := escapesScope 0 x.t


end SystemF.Claims.subst_var_no_decr
