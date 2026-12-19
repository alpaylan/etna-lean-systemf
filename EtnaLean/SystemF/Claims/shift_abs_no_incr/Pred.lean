import EtnaLean.SystemF.Variants.Sb_shift_abs_no_incr
import EtnaLean.SystemF.Variants.SpecSb_shift_abs_no_incr
import EtnaLean.SystemF.Variants.SpecSf
/-!
# SystemF/shift_abs_no_incr: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred_systemf.py` (ephyra-mono, `experiments/semantic-diff/etna-lean`)
from the blind packet `blind-lean/SYSTEMF/shift_abs_no_incr/` (`Packet/Claim.lean` and `Packet/Pred.lean`). The
packet's `SystemF.Impl` is `SystemF.Sb_shift_abs_no_incr` here (the type checker is part of the code under test:
`Valid` and `member` use the buggy checker). `P` is the property on the buggy code
(`SpecSb_shift_abs_no_incr`), `Pf` the same property on the base code (`SpecSf`, whose input type and
reduct check use the base checker). b is `member`.
-/

namespace SystemF.Claims.shift_abs_no_incr
open SystemF Typ Term Env SystemF.Sb_shift_abs_no_incr SystemF.SpecLibSb_shift_abs_no_incr Etna

structure Input where
  t : Term
  deriving Repr

/-- Only valid inputs are classified (on the buggy type checker). -/
def Valid (x : Input) : Prop := (getTyp 40 .Empty x.t).isSome = true

section
open SystemF.SpecSb_shift_abs_no_incr
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

section
open SystemF.SpecSf
/-- The property P, on the base code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

/-! ## The blind predicate (verbatim) -/

/-- In `e`, a term variable of type `ty` cannot be used as a function (`tapp = false`: applied to a
term) or as a type abstraction (`tapp = true`: applied to a type): following type-variable bounds,
`ty` promotes to a type that is not an arrow (resp. not a quantified type). -/
def unusableAs (tapp : Bool) (e : Env) (ty : Typ) : Bool :=
  match promoteTVar 40 e ty with
  | some (Arr _ _) => tapp
  | some (All _ _) => !tapp
  | some _ => true
  | none => false

/-- In the body `t` of a λ-redex (`e` its environment, `c` the term binders of the body above `t`),
there is an occurrence of the redex's own variable (`Var c`) under at least one term binder of the
body, reached without entering a redex, and every term binder of the body above it is
`unusableAs tapp`. -/
def bodyUseUnderAbs (tapp : Bool) : Env → Nat → Term → Bool
  | _, c, Var n => n == c && 1 ≤ c
  | e, c, Abs ty b => unusableAs tapp e ty && bodyUseUnderAbs tapp (EVar e ty) (c + 1) b
  | _, _, App (Abs _ _) _ => false
  | e, c, App f a => bodyUseUnderAbs tapp e c f || bodyUseUnderAbs tapp e c a
  | e, c, TAbs ty b => bodyUseUnderAbs tapp (EBound e ty) c b
  | _, _, TApp (TAbs _ _) _ => false
  | e, c, TApp f _ => bodyUseUnderAbs tapp e c f

/-- `oks` says, for each term binder above a variable `Var y` (innermost first), whether it is
unusable: the variable is bound by one of them, and every binder outside its own is unusable. -/
def boundWithUnusableOuter (oks : List Bool) (y : Nat) : Bool :=
  y < oks.length && (oks.drop (y + 1)).all id

/-- The argument `t` of a λ-redex (`e` its environment, `oks` the `unusableAs tapp` flags of the
argument's own term binders above `t`, innermost first) contains, reached without entering a redex,
an application `App (Var y) _` (`tapp = false`) or `TApp (Var y) _` (`tapp = true`) of a variable
bound inside the argument whose outer term binders inside the argument are all unusable. -/
def argUsesLocal (tapp : Bool) : Env → List Bool → Term → Bool
  | _, _, Var _ => false
  | e, oks, Abs ty b => argUsesLocal tapp (EVar e ty) (unusableAs tapp e ty :: oks) b
  | _, _, App (Abs _ _) _ => false
  | e, oks, App (Var y) a => (!tapp && boundWithUnusableOuter oks y) || argUsesLocal tapp e oks a
  | e, oks, App f a => argUsesLocal tapp e oks f || argUsesLocal tapp e oks a
  | e, oks, TAbs ty b => argUsesLocal tapp (EBound e ty) oks b
  | _, _, TApp (TAbs _ _) _ => false
  | _, oks, TApp (Var y) _ => tapp && boundWithUnusableOuter oks y
  | e, oks, TApp f _ => argUsesLocal tapp e oks f

/-- The λ-redex `App (Abs ty body) arg` in environment `e` is capturing: for the same `tapp`,
`body` uses its variable under unusable term binders and `arg` uses one of its own bound variables
as a function (or type abstraction) with only unusable term binders outside it. -/
def capturingRedex (e : Env) (ty : Typ) (body arg : Term) : Bool :=
  (bodyUseUnderAbs false (EVar e ty) 0 body && argUsesLocal false e [] arg) ||
  (bodyUseUnderAbs true (EVar e ty) 0 body && argUsesLocal true e [] arg)

/-- The term (in environment `e`) contains a `capturingRedex` reached without entering a type
redex or the argument of a λ-redex (it may sit in the body of a λ-redex). -/
def hasCapturingRedex : Env → Term → Bool
  | _, Var _ => false
  | e, Abs ty b => hasCapturingRedex (EVar e ty) b
  | e, App (Abs ty body) arg =>
    capturingRedex e ty body arg || hasCapturingRedex (EVar e ty) body
  | e, App f a => hasCapturingRedex e f || hasCapturingRedex e a
  | e, TAbs ty b => hasCapturingRedex (EBound e ty) b
  | _, TApp (TAbs _ _) _ => false
  | e, TApp f _ => hasCapturingRedex e f

/-- b(x): the closed input contains a capturing λ-redex that is not inside a type redex or inside
the argument of another λ-redex. -/
def member (x : Input) : Bool := hasCapturingRedex .Empty x.t


end SystemF.Claims.shift_abs_no_incr
