import Plausible
import EtnaLean.Test
import EtnaLean.SystemF.Props
/-!
# ETNA System F: generator strategies and the property tests

- `bespoke`: a port of `etna-rocq-systemf/Strategies/BespokeGenerator.v`'s `gSized`
  (`genExactTyp 5 Empty`, then `genExactTerm 5 Empty` of that type): well-typed closed terms by
  weighted backtracking over introductions, variables, applications and type applications;
- `bespokeRecursive`: a port of the Racket workload's generator (`etna-racket-systemf`,
  `src/Generation.rkt`, `gen:term`: `gen:exact-typ 4 Empty`, then `gen:exact-term 4 Empty`), the
  same algorithm with the differences listed below (`Racket.*`);
- `typeBased`: derived `Arbitrary` for `Typ` and `Term` (the Rocq file derives them too).

The generators do not call the implementation under test: `tshift` here is the generators' own
correct copy, so the inputs do not depend on the active mutant.

The Rocq and Racket generators return an option; here a `none` is a generator failure (`throw`),
which `Gen.backtrack` catches as their `backtrack` skips a `None` / `nothing`.

Two Rocq definitions make parts of the algorithm constant, and `bespoke` keeps them as written:
`frequency_` keeps only the weights `< 0` (none), so it always returns its default
(`genExactTyp0 e` is always `All Top (Arr (TVar 0) (TVar 0))` and `replaceTyp n ty _` is `ty`);
and `genCand`'s `if cands then _ else _` on a list takes the `then` branch only for `[]` (Coq's
`if` picks the first constructor), so with `fetchCandidateTyps _ = [Top]` it is always `None`,
and `genExactTerm`'s fifth branch (`genReplace`) always fails. Rocq also builds the body of an
introduction branch (`Abs` / `TAbs`) with `genExactTerm0`, which has no applications, so every
`App` and `TApp` it generates is outside every binder, and every redex argument is closed.

Racket's generator differs from Rocq's in exactly these points:
- `Racket.genExactTyp0`: `Arr (TVar i) (TVar i)` for a random bound type variable `i` when `e`
  binds one, `All Top (Arr (TVar 0) (TVar 0))` otherwise (Rocq: always the latter);
- `Racket.genExactTyp`: the arrow branch draws its domain directly from `genExactTyp (n - 1) e`
  when `e` binds no type variable (Rocq: `oneOf_` of the one-element list; same distribution);
- `Racket.fetchCandidateTyps`: the subterms of the type that do not mention its own bound type
  variables, with `fetchP`, `tunshift` and `fetchTyps` (Rocq: `[Top]`), `Racket.genCand` picks one
  (`nothing` only for `[]`), and `Racket.replaceTyp` uses a real `frequency`, so the fifth branch
  (`TApp` of an `All` abstracting some occurrences of a candidate) can succeed;
- `genExactTerm` with `racket.recursiveBodies`: the introduction branch builds its body with
  `genExactTerm (n - 1)` (Rocq: `genExactTerm0`), so applications occur under binders too, with
  open arguments;
- sizes 4 and 4 (Rocq: 5 and 5).
-/

namespace SystemF.Strategies
open Plausible SystemF Typ Term Env Etna

deriving instance Arbitrary for Typ
deriving instance Arbitrary for Term
deriving instance Shrinkable for Typ

/-- Shrink candidates for `Term`: each `Term` field, then each field shrunk in place (the derived
shrinker's candidates). -/
def shrinkTerm : Term → List Term
  | Var n => (Shrinkable.shrink n).map Var
  | Abs ty t => [t] ++ (Shrinkable.shrink ty).map (Abs · t) ++ (shrinkTerm t).map (Abs ty ·)
  | App t1 t2 => [t1, t2] ++ (shrinkTerm t1).map (App · t2) ++ (shrinkTerm t2).map (App t1 ·)
  | TAbs ty t => [t] ++ (Shrinkable.shrink ty).map (TAbs · t) ++ (shrinkTerm t).map (TAbs ty ·)
  | TApp t ty => [t] ++ (shrinkTerm t).map (TApp · ty) ++ (Shrinkable.shrink ty).map (TApp t ·)

instance : Shrinkable Term := ⟨shrinkTerm⟩

/-! ## Shared helpers -/

/-- The generators' own copy of the correct `tshift`. -/
def tshift (x : Nat) (typ : Typ) : Typ :=
  match typ with
  | Top => Top
  | TVar y => if x ≤ y then TVar (1 + y) else TVar y
  | Arr ty1 ty2 => Arr (tshift x ty1) (tshift x ty2)
  | All ty1 ty2 => All (tshift x ty1) (tshift (1 + x) ty2)

/-- The number of type variables bound in `e`. -/
def countTVar : Env → Nat
  | .Empty => 0
  | EVar e _ => countTVar e
  | EBound e _ => 1 + countTVar e

/-- A random type variable bound in `e`, if there is one. -/
def genExactTVar0' (e : Env) : List (Gen Typ) :=
  match countTVar e with
  | 0 => []
  | n => [do
      let n' ← Gen.choose Nat 0 (n - 1) (by omega)
      pure (TVar n'.val)]

def typ_eqb : Typ → Typ → Bool
  | Top, Top => true
  | All t1a t1b, All t2a t2b => typ_eqb t1a t2a && typ_eqb t1b t2b
  | Arr t1a t1b, Arr t2a t2b => typ_eqb t1a t2a && typ_eqb t1b t2b
  | TVar n1, TVar n2 => n1 == n2
  | _, _ => false

def tlift : Nat → Typ → Typ
  | 0, ty => ty
  | n' + 1, ty => tlift n' (tshift 0 ty)

/-- The variables of `e` whose type (shifted over the type variables bound after them) is
`ty`. -/
def genBoundHelper (n m : Nat) : Env → Typ → List Term
  | .Empty, _ => []
  | EBound e _, ty => genBoundHelper n (1 + m) e ty
  | EVar e ty', ty =>
    let rest := genBoundHelper (1 + n) m e ty
    if typ_eqb ty (tlift m ty') then Var n :: rest else rest

def genBoundVars' (e : Env) (ty : Typ) : List (Gen Term) :=
  (genBoundHelper 0 0 e ty).map pure

def genBoundVars (e : Env) (ty : Typ) : Gen Term :=
  Gen.oneOfWithDefault (throw Gen.genericFailure) (genBoundVars' e ty)

/-- The introduction form of `ty` (`Abs` for an arrow, `TAbs` for an `All`), its body drawn
from `body`; fails for `Top` and type variables. -/
def genIntro (body : Env → Typ → Gen Term) (e : Env) : Typ → Gen Term
  | Arr ty1 ty2 => Abs ty1 <$> body (EVar e ty1) ty2
  | All ty1 ty2 => TAbs ty1 <$> body (EBound e ty1) ty2
  | _ => throw Gen.genericFailure

/-- Introduction forms and variables only. -/
def genExactTerm0 (e : Env) (ty : Typ) : Gen Term :=
  Gen.backtrack
    [(1, match ty with
       | Arr ty1 ty2 => Abs ty1 <$> genExactTerm0 (EVar e ty1) ty2
       | All ty1 ty2 => TAbs ty1 <$> genExactTerm0 (EBound e ty1) ty2
       | _ => throw Gen.genericFailure),
     (1, genBoundVars e ty)]

/-- Whether every type variable of `ty` at or above `n` is free (`n` grows under `All`). -/
def fetchP (n : Nat) : Typ → Bool
  | Top => true
  | TVar n' => n ≤ n'
  | Arr ty1 ty2 => fetchP n ty1 && fetchP n ty2
  | All ty1 ty2 => fetchP n ty1 && fetchP (n + 1) ty2

def tunshift (n : Nat) : Typ → Typ
  | Top => Top
  | TVar n' => TVar (n' - n)
  | Arr ty1 ty2 => Arr (tunshift n ty1) (tunshift n ty2)
  | All ty1 ty2 => All (tunshift n ty1) (tunshift (n + 1) ty2)

/-- The subterms of `ty` that do not mention its own bound type variables (unshifted out of
them). Rocq's and Racket's `f`. -/
def fetchTyps (n : Nat) (ty : Typ) : List Typ :=
  let l1 := if fetchP n ty then [tunshift n ty] else []
  let l2 := match ty with
    | Arr ty1 ty2 => fetchTyps n ty1 ++ fetchTyps n ty2
    | All ty1 ty2 => fetchTyps n ty1 ++ fetchTyps (n + 1) ty2
    | _ => []
  l1 ++ l2

/-- What distinguishes the two bespoke algorithms' `genExactTerm`. -/
structure TermAlgorithm where
  genExactTyp : Nat → Env → Gen Typ
  genReplace : Typ → Gen (Option (Typ × Typ))
  /-- Racket builds an introduction's body with `genExactTerm (n - 1)`, Rocq with
  `genExactTerm0`. -/
  recursiveBodies : Bool

def genExactTerm (a : TermAlgorithm) : Nat → Env → Typ → Gen Term
  | 0, e, ty => genExactTerm0 e ty
  | n' + 1, e, ty =>
    Gen.backtrack
      [(1, genExactTerm0 e ty),
       (1, if a.recursiveBodies then genIntro (genExactTerm a n') e ty
           else genIntro genExactTerm0 e ty),
       (1, do
         let ty1 ← a.genExactTyp n' e
         let t1 ← genExactTerm a n' e (Arr ty1 ty)
         let t2 ← genExactTerm a n' e ty1
         pure (App t1 t2)),
       (1, do
         let ty1 ← a.genExactTyp n' e
         let t1 ← genExactTerm a n' e (All ty1 (tshift 0 ty))
         pure (TApp t1 ty1)),
       (1, do
         match ← a.genReplace ty with
         | none => throw Gen.genericFailure
         | some (ty2, ty12) =>
           let t1 ← genExactTerm a n' e (All ty2 ty12)
           pure (TApp t1 ty2))]

/-! ## Rocq's generator (`bespoke`) -/

def withBase {α β γ : Type} (fb : β → Gen α) (fc : List γ → Gen α) (b : β) (cs : List γ) :
    Gen α :=
  match cs with
  | [] => fb b
  | _ => fc cs

/-- As in Rocq: the filter keeps the weights `< 0`, i.e. none, so this is always `ga`. -/
def frequency_ {α : Type} (ga : Gen α) (ias : List (Nat × Gen α)) : Gen α :=
  let ias' := ias.filter fun ia => Nat.blt ia.1 0
  withBase (fun x => x) (fun cs => Gen.frequency ga cs) ga ias'

def genExactTyp0 (e : Env) : Gen Typ :=
  let base := pure (All Top (Arr (TVar 0) (TVar 0)))
  let gs := (genExactTVar0' e).map fun g => do
    let ty ← g
    pure (Arr ty ty)
  frequency_ base (gs.map fun g => (1, g))

def genExactTyp : Nat → Env → Gen Typ
  | 0, e => genExactTyp0 e
  | n' + 1, e =>
    Gen.frequency (pure Top)
      [(2, do
         let ty1 ← Gen.oneOfWithDefault (pure Top) [pure Top, genExactTyp n' e]
         let ty2 ← genExactTyp n' (EBound e ty1)
         pure (All ty1 ty2)),
       (2, do
         let ty1 ← Gen.oneOfWithDefault (pure Top) (genExactTyp n' e :: genExactTVar0' e)
         let ty2 ← genExactTyp n' (EVar e ty1)
         pure (Arr ty1 ty2)),
       (1, genExactTyp0 e)]

def replaceTyp (n : Nat) (ty ty' : Typ) : Gen Typ :=
  let g1 := if typ_eqb ty ty' then [(n + 2, pure (TVar n))] else [(1, pure ty)]
  let g2 := match ty with
    | Arr ty1 ty2 => do
      let ty1' ← replaceTyp n ty1 ty'
      let ty2' ← replaceTyp n ty2 ty'
      pure (Arr ty1' ty2')
    | All ty1 ty2 => do
      let ty1' ← replaceTyp n ty1 ty'
      let ty2' ← replaceTyp (n + 1) ty2 (tshift 0 ty')
      pure (All ty1' ty2')
    | _ => frequency_ (pure ty) g1
  frequency_ (pure ty) ((n + 2, g2) :: g1)

def fetchCandidateTyps (_ty : Typ) : List Typ := [Top]

/-- Rocq's `if cands then oneOf_ .. else returnGen None`: `then` for `[]`, `else` otherwise. -/
def genCand (ty : Typ) : Gen (Option Typ) :=
  let cands := fetchCandidateTyps ty
  match cands with
  | [] => Gen.oneOfWithDefault (pure (some Top)) (cands.map fun x => pure (some x))
  | _ => pure none

def genReplace (ty : Typ) : Gen (Option (Typ × Typ)) := do
  match ← genCand ty with
  | none => pure none
  | some ty1 =>
    let ty2 ← replaceTyp 0 (tshift 0 ty) (tshift 0 ty1)
    pure (some (ty1, ty2))

def rocq : TermAlgorithm := ⟨genExactTyp, genReplace, false⟩

def gSized : Gen Term := do
  let typ ← genExactTyp 5 .Empty
  genExactTerm rocq 5 .Empty typ

/-! ## Racket's generator (`bespokeRecursive`) -/

namespace Racket

/-- `gen:exact-typ0`. -/
def genExactTyp0 (e : Env) : Gen Typ :=
  match genExactTVar0' e with
  | [] => pure (All Top (Arr (TVar 0) (TVar 0)))
  | g :: _ => do
    let ty ← g
    pure (Arr ty ty)

/-- `gen:exact-typ`. -/
def genExactTyp : Nat → Env → Gen Typ
  | 0, e => genExactTyp0 e
  | n' + 1, e =>
    Gen.frequency (pure Top)
      [(2, do
         let ty1 ← Gen.oneOfWithDefault (pure Top) [pure Top, genExactTyp n' e]
         let ty2 ← genExactTyp n' (EBound e ty1)
         pure (All ty1 ty2)),
       (2, do
         let ty1 ← match genExactTVar0' e with
           | [] => genExactTyp n' e
           | gs => Gen.oneOfWithDefault (genExactTyp n' e) (genExactTyp n' e :: gs)
         let ty2 ← genExactTyp n' (EVar e ty1)
         pure (Arr ty1 ty2)),
       (1, genExactTyp0 e)]

/-- `fetch-candidate-typs`. -/
def fetchCandidateTyps (ty : Typ) : List Typ := fetchTyps 0 ty

/-- `gen:cand`. -/
def genCand (ty : Typ) : Gen (Option Typ) :=
  match fetchCandidateTyps ty with
  | [] => pure none
  | cands => Gen.oneOfWithDefault (pure none) (cands.map fun x => pure (some x))

/-- `gen:replace-typ`. -/
def replaceTyp (n : Nat) (ty ty' : Typ) : Gen Typ :=
  let g1 := if typ_eqb ty ty' then (n + 2, pure (TVar n)) else (1, pure ty)
  let g2 := match ty with
    | Arr ty1 ty2 => do
      let ty1' ← replaceTyp n ty1 ty'
      let ty2' ← replaceTyp n ty2 ty'
      pure (Arr ty1' ty2')
    | All ty1 ty2 => do
      let ty1' ← replaceTyp n ty1 ty'
      let ty2' ← replaceTyp (n + 1) ty2 (tshift 0 ty')
      pure (All ty1' ty2')
    | _ => Gen.frequency (pure ty) [g1]
  Gen.frequency (pure ty) [g1, (2 + n, g2)]

/-- `gen:replace`. -/
def genReplace (ty : Typ) : Gen (Option (Typ × Typ)) := do
  match ← genCand ty with
  | none => pure none
  | some ty1 =>
    let ty2 ← replaceTyp 0 (tshift 0 ty) (tshift 0 ty1)
    pure (some (ty1, ty2))

def racket : TermAlgorithm := ⟨genExactTyp, genReplace, true⟩

/-- `gen:term`. -/
def gTerm : Gen Term := do
  let typ ← genExactTyp 4 .Empty
  genExactTerm racket 4 .Empty typ

end Racket

def bespoke : Strategy Term := ⟨"bespoke", gSized⟩
def bespokeRecursive : Strategy Term := ⟨"bespokeRecursive", Racket.gTerm⟩
def typeBased : Strategy Term := ⟨"typeBased", Arbitrary.arbitrary⟩

def strategies : List (Strategy Term) := [bespoke, bespokeRecursive, typeBased]

def tests (s : Strategy Term) (p : Props) : List (String × Test) :=
  let gT := s.gen
  [("SinglePreserve", forAll gT fun t => check (p.SinglePreserve t)),
   ("MultiPreserve", forAll gT fun t => check (p.MultiPreserve t))]

end SystemF.Strategies
