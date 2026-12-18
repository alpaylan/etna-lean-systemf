/-
Copyright (c) 2026 Harrison Goldstein & Ernest Ng. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Harrison Goldstein & Ernest Ng
-/
import Basalt.Combinators
import Basalt.Sized
import EtnaLean.SystemF.Strategies
/-!
# ETNA System F: a Basalt generator of closed well-typed terms

Follows Basalt's STLC example, https://github.com/hgoldstein95/basalt at commit `ffca97e`
(`ffca97ec79534b2f75b50058cfb8655a24416920`; MIT license, Copyright (c) 2026 Harrison Goldstein &
Ernest Ng, notice above): `BasaltExamples/STLC/GenType.lean` (`genType`) and
`BasaltExamples/STLC/GenTerm.lean` (`varsWithType`, `genZero`, `genTerm`), as etna-lean-stlc's
`BasaltStlc.Gen` ports them, extended to System F with subtyping and bounded by Basalt's ambient
size as etna-lean-stlc's `genTypeSized` / `genTermSized` are. Basalt has no System F example, so
this ports the algorithm, not code: a type first, then a term of that type, choosing uniformly
among the smallest term, a variable, an application at a generated argument type, the
introduction form of the type and (new here) a type application.

- `genTypeSized n`: a type over `n` bound type variables: with probability 1/2 a leaf (`Top` or one
  of the `n` type variables, uniformly), otherwise `Arr` or `All` (the `All`'s body over `n + 1`)
  of two recursive draws.
- `genTermSized e τ`: a term whose type is a subtype of `τ` in `e`, uniformly among
  - `genZero e τ`: the smallest term (`Abs Top (Var 0)` for `Top`, the introduction forms for
    `Arr` / `All`, a variable below `τ` for a type variable);
  - a variable of `e` whose type is below `τ` (`varsBelow`, `isSub`), when there is one;
  - an application `App e1 e2` at an argument type `A` drawn by `genInhabitedType`, with
    `e1 ← genTermSized e (Arr A τ)` and `e2 ← genTermSized e A`;
  - the introduction form of `τ` (`Abs` / `TAbs`, its body from `genTermSized` under the binder;
    for `Top`, a term of a type drawn by `genInhabitedType`); none for a type variable;
  - a type application `TApp e1 S`: a bound `B ← genTypeSized`, an argument `S ← genSubtype e B`
    (so `S <: B`), and `e1 ← genTermSized e (All B T)`, where `T` is `tshift 0 τ` with some of its
    occurrences of `S` replaced by the new type variable (`genTAppBody`), so that substituting `S`
    gives back `τ`.

  At size `k + 1` the recursive calls (and the types drawn) are at size `k`; at size `0` only
  `genZero` and a variable remain (`genTypeSized`: a leaf), so a type's depth and a term's depth are
  at most the size (`genSubtype`'s structural part follows its bound's structure).

Bodies are generated recursively, so redexes can have open arguments; bounds are drawn over the
type variables in scope, so they mention outer type variables; and `isSub` follows bounds, so a
variable of type `X` with `X <: Arr A τ'` is used as a function (`getBound`'s result matters).
`genTermSized` is called only at types `zero` inhabits, which every branch preserves.

Neither generator calls the implementation under test: `tshift` and `countTVar` are the root
package's generator copies (`SystemF.Strategies`), and `tvarBound` here is a copy of the correct
`getBound`, so the inputs do not depend on the active mutant.

There is no unbounded variant (STLC's `genTyped`): see the README (`basaltTyped`).
-/

namespace BasaltSystemF
open SystemF Typ Term Env
open SystemF.Strategies (tshift countTVar)

/-- The bound of type variable `i` in `e`, shifted into `e` (the correct `getBound`). -/
def tvarBound : Env → Nat → Option Typ
  | .Empty, _ => none
  | EVar e _, i => tvarBound e i
  | EBound _ ty, 0 => some (tshift 0 ty)
  | EBound e _, i + 1 => (tshift 0 ·) <$> tvarBound e i

/-- The term variables of `e` with their types, shifted into `e` (the correct `getVar`),
innermost first. -/
def varTypes : Env → List (Nat × Typ)
  | .Empty => []
  | EVar e ty => (0, ty) :: (varTypes e).map fun (i, t) => (i + 1, t)
  | EBound e _ => (varTypes e).map fun (i, t) => (i, tshift 0 t)

/-- `ty1 <: ty2` in `e`, by the rules of `subCheck` with equal bounds for `All` (reflexivity, `Top`,
a type variable's bound, arrows), to recursion depth `fuel`. -/
def subBy : Nat → Env → Typ → Typ → Bool
  | 0, _, _, _ => false
  | fuel + 1, e, ty1, ty2 =>
    ty1 == ty2 || ty2 == Top ||
      match ty1, ty2 with
      | TVar i, _ =>
        match tvarBound e i with
        | some b => subBy fuel e b ty2
        | none => false
      | Arr s1 s2, Arr t1 t2 => subBy fuel e t1 s1 && subBy fuel e s2 t2
      | All s1 s2, All t1 t2 => s1 == t1 && subBy fuel (EBound e t1) s2 t2
      | _, _ => false

/-- `subBy` at the properties' fuel (`getTyp 40`). -/
def isSub (e : Env) (ty1 ty2 : Typ) : Bool := subBy 40 e ty1 ty2

/-- The variables of `e` whose type is below `ty` (`isSub`). -/
def varsBelow (e : Env) (ty : Typ) : List Term :=
  (varTypes e).filterMap fun (i, t) => if isSub e t ty then some (Var i) else none

/-- The smallest term of type `ty` in `e`, if `ty` is inhabited that way: `Abs Top (Var 0)` for
`Top`, `Abs` / `TAbs` over the smallest body for `Arr` / `All`, and the innermost variable below a
type variable. -/
def zero (e : Env) : Typ → Option Term
  | Top => some (Abs Top (Var 0))
  | TVar i => (varsBelow e (TVar i)).head?
  | Arr ty1 ty2 => Abs ty1 <$> zero (EVar e ty1) ty2
  | All ty1 ty2 => TAbs ty1 <$> zero (EBound e ty1) ty2

/-- `zero e ty` as a generator (`Var 0`, which does not type-check, if there is none;
`genTermSized` is never called at such a type). -/
def genZero [Gen G] (e : Env) (ty : Typ) : G Term :=
  pure ((zero e ty).getD (Var 0))

/-- `Top` or one of the `n` type variables, uniformly. -/
def genTypeLeaf [Gen G] (n : Nat) : G Typ := do
  let i ← chooseNat 0 n
  return if i < n then TVar i else Top

/-- An arbitrary type over `n` bound type variables, its depth bounded by the size. -/
def genTypeSized [Gen G] [Sized G] [MonoSized G] (n : Nat) : G Typ :=
  Sized.sized fun
    | 0 => genTypeLeaf n
    | k + 1 =>
      oneOf! [
        fun _ => genTypeLeaf n,
        fun _ => oneOf! [
          fun _ => do
            let ty1 ← Sized.resize k (genTypeSized n)
            let ty2 ← Sized.resize k (genTypeSized n)
            return Arr ty1 ty2,
          fun _ => do
            let ty1 ← Sized.resize k (genTypeSized n)
            let ty2 ← Sized.resize k (genTypeSized (n + 1))
            return All ty1 ty2]]
partial_fixpoint

/-- Draws from `genTypeSized (countTVar e)` until the type is inhabited in `e` (`zero`). -/
def genInhabitedType [Gen G] [Sized G] [MonoSized G] (e : Env) : G Typ := do
  let ty ← genTypeSized (countTVar e)
  if (zero e ty).isSome then return ty else genInhabitedType e
partial_fixpoint

/-- A subtype of `b` in `e`, uniformly among `b` itself, a type variable below `b` (`b` if there
is none), and, by structure, any type for `Top`, an arrow with a subtype codomain, or an `All` with
a subtype body (`b` for a type variable). -/
def genSubtype [Gen G] [Sized G] [MonoSized G] (e : Env) (b : Typ) : G Typ :=
  let below := (List.range (countTVar e)).filterMap fun i =>
    if TVar i != b && isSub e (TVar i) b then some (TVar i) else none
  oneOf! [
    fun _ => pure b,
    fun _ => match below with
      | [] => pure b
      | v :: vs => elements (v :: vs),
    fun _ => match b with
      | Top => genTypeSized (countTVar e)
      | TVar _ => pure b
      | Arr b1 b2 => do
        let b2' ← genSubtype e b2
        return Arr b1 b2'
      | All b1 b2 => do
        let b2' ← genSubtype (EBound e b1) b2
        return All b1 b2']
partial_fixpoint

/-- `ty` (under `d` type binders) with each occurrence of `s` independently kept or replaced by
`TVar d` (`s` shifted under each `All`, as `tsubst` shifts what it substitutes), so that `tsubst`
of the result at `d` gives back `ty` unshifted at `d`. -/
def abstractTyp [Gen G] (d : Nat) (s ty : Typ) : G Typ :=
  if ty = s then oneOf! [fun _ => pure (TVar d), fun _ => pure ty]
  else
    match ty with
    | Arr ty1 ty2 => do
      let ty1' ← abstractTyp d s ty1
      let ty2' ← abstractTyp d s ty2
      return Arr ty1' ty2'
    | All ty1 ty2 => do
      let ty1' ← abstractTyp d s ty1
      let ty2' ← abstractTyp (d + 1) (tshift 0 s) ty2
      return All ty1' ty2'
    | _ => pure ty
partial_fixpoint

/-- The body type `T` of a type application at argument `s`, bound `b`, for a result of type `ty`
(`tsubst T 0 s = ty`): `tshift 0 ty` with some occurrences of `s` abstracted (`abstractTyp`), or
`tshift 0 ty` itself when that is not inhabited (`zero`) under the new binder. -/
def genTAppBody [Gen G] (e : Env) (b s ty : Typ) : G Typ := do
  let body ← abstractTyp 0 (tshift 0 s) (tshift 0 ty)
  return if (zero (EBound e b) body).isSome then body else tshift 0 ty

/-- The weight of a branch that exists only when `b`. -/
def weightIf (b : Bool) : Nat := if b then 1 else 0

/-- A term whose type is a subtype of `τ` in `e`, its depth bounded by the size, choosing uniformly
between `genZero`, a variable below `τ` when `e` has one, an application at an inhabited argument
type, the introduction form of `τ` when it has one (not for a type variable), and a type
application. -/
def genTermSized [Gen G] [Sized G] [MonoSized G] (e : Env) (τ : Typ) : G Term :=
  let vars := varsBelow e τ
  let isTVar := match τ with | TVar _ => true | _ => false
  Sized.sized fun
    | 0 =>
      match vars with
      | [] => genZero e τ
      | v :: vs => oneOf! [fun _ => genZero e τ, fun _ => elements (v :: vs)]
    | k + 1 =>
      frequency! [
        (1, fun _ => genZero e τ),
        (weightIf !vars.isEmpty, fun _ => match vars with
          | [] => genZero e τ
          | v :: vs => elements (v :: vs)),
        (1, fun _ => do
          let argTy ← Sized.resize k (genInhabitedType e)
          let e1 ← Sized.resize k (genTermSized e (Arr argTy τ))
          let e2 ← Sized.resize k (genTermSized e argTy)
          return App e1 e2),
        (weightIf !isTVar, fun _ => match τ with
          | Top => do
            let ty ← Sized.resize k (genInhabitedType e)
            Sized.resize k (genTermSized e ty)
          | Arr ty1 ty2 => do
            let t ← Sized.resize k (genTermSized (EVar e ty1) ty2)
            return Abs ty1 t
          | All ty1 ty2 => do
            let t ← Sized.resize k (genTermSized (EBound e ty1) ty2)
            return TAbs ty1 t
          | TVar _ => genZero e τ),
        (1, fun _ => do
          let b ← Sized.resize k (genTypeSized (countTVar e))
          let s ← Sized.resize k (genSubtype e b)
          let body ← genTAppBody e b s τ
          let t ← Sized.resize k (genTermSized e (All b body))
          return TApp t s)] (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
partial_fixpoint

/-- A closed well-typed term: an inhabited closed type of depth at most the size, then a closed
term of that type of depth at most the size. -/
def genTypedSized [Gen G] [Sized G] [MonoSized G] : G Term := do
  let τ ← genInhabitedType .Empty
  genTermSized .Empty τ

end BasaltSystemF
