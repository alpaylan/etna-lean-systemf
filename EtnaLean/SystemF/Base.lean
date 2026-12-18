/-!
# ETNA System F: the declarations every variant shares

Port of `etna-rocq-systemf/Src/Impl.v` (`workloads/Coq/SystemF/Src/Impl.v` of
github.com/jwshii/etna): the types, terms, typing environments and evaluation contexts of System F
with subtyping (F<:), in de Bruijn notation. Shared by the correct code and every mutant.
-/

namespace SystemF

/-- Types: `Top`, type variables, arrows and bounded quantification `All bound body`. -/
inductive Typ where
  | Top
  | TVar : Nat → Typ
  | Arr : Typ → Typ → Typ
  | All : Typ → Typ → Typ
  deriving Repr, DecidableEq, Inhabited

/-- Terms: variables, abstractions, applications, type abstractions `TAbs bound body` and type
applications. -/
inductive Term where
  | Var : Nat → Term
  | Abs : Typ → Term → Term
  | App : Term → Term → Term
  | TAbs : Typ → Term → Term
  | TApp : Term → Typ → Term
  deriving Repr, DecidableEq, Inhabited

/-- Typing environments, innermost binding last: `EVar e ty` binds a term variable of type `ty`,
`EBound e ty` a type variable with bound `ty`. -/
inductive Env where
  | Empty
  | EVar : Env → Typ → Env
  | EBound : Env → Typ → Env
  deriving Repr, DecidableEq, Inhabited

/-- Evaluation contexts. -/
inductive Ctx where
  | Hole
  | AppFun : Ctx → Term → Ctx
  | AppArg : Ctx → Term → Ctx
  | TypFun : Ctx → Typ → Ctx
  deriving Repr, DecidableEq, Inhabited

end SystemF
