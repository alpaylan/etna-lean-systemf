import EtnaLean.SystemF.Variants.Sb_subst_abs_no_shift
import EtnaLean.SystemF.Variants.SpecSb_subst_abs_no_shift
import EtnaLean.SystemF.Variants.SpecSf
/-!
# SystemF/subst_abs_no_shift: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred_systemf.py` (ephyra-mono, `experiments/semantic-diff/etna-lean`)
from the blind packet `blind-lean/SYSTEMF/subst_abs_no_shift/` (`Packet/Claim.lean` and `Packet/Pred.lean`). The
packet's `SystemF.Impl` is `SystemF.Sb_subst_abs_no_shift` here (the type checker is part of the code under test:
`Valid` and `member` use the buggy checker). `P` is the property on the buggy code
(`SpecSb_subst_abs_no_shift`), `Pf` the same property on the base code (`SpecSf`, whose input type and
reduct check use the base checker). b is `member`.
-/

namespace SystemF.Claims.subst_abs_no_shift
open SystemF Typ Term Env SystemF.Sb_subst_abs_no_shift SystemF.SpecLibSb_subst_abs_no_shift Etna

structure Input where
  t : Term
  deriving Repr

/-- Only valid inputs are classified (on the buggy type checker). -/
def Valid (x : Input) : Prop := (getTyp 40 .Empty x.t).isSome = true

section
open SystemF.SpecSb_subst_abs_no_shift
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

section
open SystemF.SpecSf
/-- The property P, on the base code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

/-! ## The blind predicate (verbatim) -/

/-- `binderChainToBound e eb m body`: `body` is a chain of `Abs` / `TAbs` binders (nothing else)
ending in the variable bound by the enclosing redex λ, which sits under `m` term binders of the
chain, with `m ≥ 1` (the occurrence is under at least one inner λ). `e` is the typing environment
of the input walked down to the occurrence (`EVar` for `Abs`, `EBound` for `TAbs`), `eb` the
subtyping environment (type binders only, `EBound`). Returns the two environments at the
occurrence and the number `m` of inner λs. -/
def binderChainToBound : Env → Env → Nat → Term → Option (Env × Env × Nat)
  | e, eb, m, Abs c b => binderChainToBound (EVar e c) eb (m + 1) b
  | e, eb, m, TAbs d b => binderChainToBound (EBound e d) (EBound eb d) m b
  | e, eb, m, Var j => if j = m ∧ 1 ≤ m then some (e, eb, m) else none
  | _, _, _, _ => none

/-- The index, in the environment at the occurrence, of the binder that the argument's index `k`
names when read at the occurrence, past `m` inner λs (the redex λ itself is not counted): one of
the inner λs if `k < m`, otherwise a binder of the redex's own environment, `k - m` outward. -/
def capturingIndex (k m : Nat) : Nat := if k < m then k else k + 1

/-- `capturedRedex e eb t`: `t` is a β-redex `App (Abs B body) (Var k)` whose `body` is a pure
binder chain ending in the λ-bound variable under `m ≥ 1` inner λs (`binderChainToBound`), and,
at that occurrence, the type of the binder named by index `k` (`capturingIndex k m`) is not a
subtype (`subCheck` at fuel 1000, type binders only) of the occurrence's own type, the type of the
redex λ's variable there. `e` / `eb` are the typing / subtyping environments of the input at `t`. -/
def capturedRedex (e eb : Env) : Term → Bool
  | App (Abs b body) (Var k) =>
    match binderChainToBound (EVar e b) eb 0 body with
    | some (eo, ebo, m) =>
      match getVar eo (capturingIndex k m), getVar eo m with
      | some capTy, some occTy => !(subCheck 1000 ebo capTy occTy)
      | _, _ => false
    | none => false
  | _ => false

/-- `binderSpine e eb t`: `t` is a chain of `Abs` / `TAbs` binders ending in a `capturedRedex`
(walking the input's binders into the typing environment `e` and the subtyping environment `eb`). -/
def binderSpine : Env → Env → Term → Bool
  | e, eb, Abs ty t => binderSpine (EVar e ty) eb t
  | e, eb, TAbs ty t => binderSpine (EBound e ty) (EBound eb ty) t
  | e, eb, t => capturedRedex e eb t

/-- b(x): the closed term is binders around a single β-redex with a variable argument, whose body
is binders around the bound variable, and the binder the argument's index names at that
occurrence has a type that is not a subtype of the occurrence's type. -/
def member (x : Input) : Bool := binderSpine .Empty .Empty x.t


end SystemF.Claims.subst_abs_no_shift
