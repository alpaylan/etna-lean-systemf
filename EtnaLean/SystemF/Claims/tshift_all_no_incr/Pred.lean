import EtnaLean.SystemF.Variants.Sb_tshift_all_no_incr
import EtnaLean.SystemF.Variants.SpecSb_tshift_all_no_incr
import EtnaLean.SystemF.Variants.SpecSf
/-!
# SystemF/tshift_all_no_incr: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred_systemf.py` (ephyra-mono, `experiments/semantic-diff/etna-lean`)
from the blind packet `blind-lean/SYSTEMF/tshift_all_no_incr/` (`Packet/Claim.lean` and `Packet/Pred.lean`). The
packet's `SystemF.Impl` is `SystemF.Sb_tshift_all_no_incr` here (the type checker is part of the code under test:
`Valid` and `member` use the buggy checker). `P` is the property on the buggy code
(`SpecSb_tshift_all_no_incr`), `Pf` the same property on the base code (`SpecSf`, whose input type and
reduct check use the base checker). b is `member`.
-/

namespace SystemF.Claims.tshift_all_no_incr
open SystemF Typ Term Env SystemF.Sb_tshift_all_no_incr SystemF.SpecLibSb_tshift_all_no_incr Etna

structure Input where
  t : Term
  deriving Repr

/-- Only valid inputs are classified (on the buggy type checker). -/
def Valid (x : Input) : Prop := (getTyp 40 .Empty x.t).isSome = true

section
open SystemF.SpecSb_tshift_all_no_incr
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

section
open SystemF.SpecSf
/-- The property P, on the base code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

/-! ## The blind predicate (verbatim) -/

/-- `ty` is a quantified type `∀ X <: S. X` whose body is its own bound variable (de Bruijn
`TVar 0` directly under the `All`); returns the bound `S`. -/
def selfVarAll : Typ → Option Typ
  | All s (TVar 0) => some s
  | _ => none

/-- `s` can never be a subtype of `t`, judging only from their constructors, whatever the
type variables of the flexible side stand for (the other side's type variables stay type
variables; `tRigid` says that this is `t`, and the sides swap at contravariant positions):
`t` is not `Top`, `s` is not a type variable, and either `s` is `Top`, or `t` is a rigid type
variable, or the outer constructors of `s` and `t` differ, or both are arrows (or both
quantifiers) with an unrelated domain/bound pair (contravariant) or codomain/body pair. -/
def clash (tRigid : Bool) : Typ → Typ → Bool
  | _, Top => false
  | TVar _, _ => false
  | _, TVar _ => tRigid
  | Top, _ => true
  | Arr s1 s2, Arr t1 t2 => clash (!tRigid) t1 s1 || clash tRigid s2 t2
  | All s1 s2, All t1 t2 => clash (!tRigid) t1 s1 || clash tRigid s2 t2
  | _, _ => true
termination_by s t => sizeOf s + sizeOf t

/-- A chain of binders `λ:C` / `Λ<:C` in front of a term: the number of term binders `λ` in
it, the bound of its outermost `Λ` (if it has one), and the term after the chain. -/
def binderChain : Term → Nat × Option Typ × Term
  | Abs _ b =>
    let (l, d, e) := binderChain b
    (l + 1, d, e)
  | TAbs c b =>
    let (l, _, e) := binderChain b
    (l, some c, e)
  | t => (0, none, t)

/-- The term variable `Var j`, seen under `l` more term binders, is one of `vs` (annotations
of term binders, innermost first) and is annotated `∀ X <: S. X`; returns `S`. -/
def selfVarAt (vs : List Typ) (l j : Nat) : Option Typ :=
  if l ≤ j then
    match vs[j - l]? with
    | some a => selfVarAll a
    | none => none
  else none

/-- The type that decides the comparison, `d`, seen under `under` type binders more than the
spine's type binders `bs` (innermost first): `d` itself unless it is a type variable; a type
variable bound by the spine stands for its bound in `bs`, provided `τ` is not that same
variable; a type variable bound below the spine is not decided (`none`). -/
def decidingType (bs : List Typ) (under : Nat) (τ : Typ) : Typ → Option Typ
  | TVar n =>
    if under ≤ n then
      if τ = TVar (n - under) then none else bs[n - under]?
    else none
  | d => some d

/-- The body of a type redex `(Λ<:B. body) [τ]` is a binder chain ending in `x` or `x [σ]`,
where `x` is one of `vs` with annotation `∀ X <: S. X`, and the deciding type clashes with `τ`
(`clash true`): the bound of the outermost `Λ` of the chain, or without one `S` (for `x`) / `σ`
(for `x [σ]`), resolved through the spine's bounds `bs` by `decidingType`. -/
def selfVarRedexBody (bs vs : List Typ) (body : Term) (τ : Typ) : Bool :=
  match binderChain body with
  | (l, d, Var j) =>
    match selfVarAt vs l j with
    | some s =>
      match (match d with
        | some c => decidingType bs 1 τ c
        | none => decidingType bs 0 τ s) with
      | some e => clash true e τ
      | none => false
    | none => false
  | (l, d, TApp (Var j) σ) =>
    match selfVarAt vs l j with
    | some _ =>
      match decidingType bs 1 τ (d.getD σ) with
      | some e => clash true e τ
      | none => false
    | none => false
  | _ => false

/-- The type redex `(Λ<:(∀ X <: S. X). λ:X'. x [σ]) [τ]`, where the term binder is annotated
with the redex's own type variable `X'`, `x` is that term binder, `τ` is some `∀ Y <: S'. Y`,
and `σ` clashes with `τ` (`clash true`). -/
def selfBoundRedex (b : Typ) (body : Term) (τ : Typ) : Bool :=
  match selfVarAll b, body, selfVarAll τ with
  | some _, Abs (TVar 0) (TApp (Var 0) σ), some _ => clash true σ τ
  | _, _, _ => false

/-- Walking the input's outer spine of binders `λ` / `Λ`, with `bs` the bounds of its type
binders and `vs` the annotations of the term binders passed since the last type binder (both
innermost first), the spine ends in
- a type redex hit by `selfVarRedexBody` or `selfBoundRedex`, or
- `(Λ<:B. x) [τ] [σ]` with `x` one of `vs` annotated `∀ X <: S. X` and `σ` clashing with
  `τ` (`clash false`: here `σ` is the rigid side). -/
def spineHit (bs vs : List Typ) : Term → Bool
  | Abs a b => spineHit bs (a :: vs) b
  | TAbs c b => spineHit (c :: bs) [] b
  | TApp (TAbs b body) τ => selfVarRedexBody bs vs body τ || selfBoundRedex b body τ
  | TApp (TApp (TAbs _ (Var j)) τ) σ => (selfVarAt vs 0 j).isSome && clash false σ τ
  | _ => false

/-- b(x): the term is a spine of binders ending in a type redex (possibly applied to one more
type) whose body hands back a term variable of type `∀ X <: S. X` (bound on the spine with no
type binder in between, or bounded by the redex's own type variable), so that the type checker
shifts that type under the redex's type binder, and the type the input gets this way is
constructor-wise unrelated to the one the variable keeps after the step. -/
def member (x : Input) : Bool := spineHit [] [] x.t


end SystemF.Claims.tshift_all_no_incr
