import EtnaLean.SystemF.Variants.Sb_subst_typ_tabs_no_shift
import EtnaLean.SystemF.Variants.SpecSb_subst_typ_tabs_no_shift
import EtnaLean.SystemF.Variants.SpecSf
/-!
# SystemF/subst_typ_tabs_no_shift: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred_systemf.py` (ephyra-mono, `experiments/semantic-diff/etna-lean`)
from the blind packet `blind-lean/SYSTEMF/subst_typ_tabs_no_shift/` (`Packet/Claim.lean` and `Packet/Pred.lean`). The
packet's `SystemF.Impl` is `SystemF.Sb_subst_typ_tabs_no_shift` here (the type checker is part of the code under test:
`Valid` and `member` use the buggy checker). `P` is the property on the buggy code
(`SpecSb_subst_typ_tabs_no_shift`), `Pf` the same property on the base code (`SpecSf`, whose input type and
reduct check use the base checker). b is `member`.
-/

namespace SystemF.Claims.subst_typ_tabs_no_shift
open SystemF Typ Term Env SystemF.Sb_subst_typ_tabs_no_shift SystemF.SpecLibSb_subst_typ_tabs_no_shift Etna

structure Input where
  t : Term
  deriving Repr

/-- Only valid inputs are classified (on the buggy type checker). -/
def Valid (x : Input) : Prop := (getTyp 40 .Empty x.t).isSome = true

section
open SystemF.SpecSb_subst_typ_tabs_no_shift
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

section
open SystemF.SpecSf
/-- The property P, on the base code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

/-! ## The blind predicate (verbatim) -/

/-- `ty` is not a type variable. -/
def nonVar : Typ → Bool
  | TVar _ => false
  | _ => true

/-- `ty` has a free type variable, i.e. some `TVar i` with `i` at least the number `k` of `All`
binders of `ty` above it. -/
def typHasFree : Nat → Typ → Bool
  | _, Top => false
  | k, TVar i => decide (k ≤ i)
  | k, Arr a b => typHasFree k a || typHasFree k b
  | k, All a b => typHasFree k a || typHasFree (k + 1) b

/-- `TVar n` (adjusted under `All` binders) occurs in `ty`. -/
def typMentions : Nat → Typ → Bool
  | _, Top => false
  | n, TVar i => i == n
  | n, Arr a b => typMentions n a || typMentions n b
  | n, All a b => typMentions n a || typMentions (n + 1) b

/-- `ty` has a free variable `TVar i` (`i ≥ k`, `k` the `All` binders above it) that is rejected
at polarity `pos`: either `pos` is true, or the spine binder it names (`tflags` lists, innermost
first, whether each spine type binder has a non-variable bound) has a non-variable bound. -/
def freeRejected (tflags : List Bool) : Bool → Nat → Typ → Bool
  | _, _, Top => false
  | pos, k, TVar i => decide (k ≤ i) && (pos || tflags.getD (i - k) false)
  | pos, k, Arr a b => freeRejected tflags (!pos) k a || freeRejected tflags pos k b
  | pos, k, All a b => freeRejected tflags (!pos) k a || freeRejected tflags pos (k + 1) b

/-- `TVar n` (adjusted under `All` binders) occurs in `a` at a position where, with `ty` put
there, some free variable of `ty` is rejected (`freeRejected`), starting at polarity `pos`. -/
def occRejected (tflags : List Bool) (ty : Typ) : Bool → Nat → Typ → Bool
  | _, _, Top => false
  | pos, n, TVar i => i == n && freeRejected tflags pos 0 ty
  | pos, n, Arr a b => occRejected tflags ty (!pos) n a || occRejected tflags ty pos n b
  | pos, n, All a b => occRejected tflags ty (!pos) n a || occRejected tflags ty pos (n + 1) b

/-- `a` is a quantified type `All (TVar n) _` whose bound is exactly `TVar n`. -/
def allBoundIs (n : Nat) : Typ → Bool
  | All (TVar i) _ => i == n
  | _ => false

/-- A spine type binder: its bound, whether its bound stays a non-variable once `X` is replaced by
`ty`, and whether its bound is `All X _` with the binder at the top of the body spine (no `TAbs` of
the body above it). -/
abbrev TBinder := Typ × Bool × Bool

/-- A spine term binder: its annotation, whether the annotation mentions `X` deeply (with `ty`
having a free variable), the number of spine type binders above it, and the index of `X` at the
binder (`none` on the outer spine, where `X` is not in scope). -/
abbrev VBinder := Typ × Bool × Nat × Option Nat

/-- The spine type binder named by `TVar m` in the annotation of a spine term binder that has `tlen`
spine type binders above it (`xAt`: the index of `X` there), looked up in `tbs`, the current spine
type binders, innermost first. `none` if `TVar m` is `X` itself or out of range. -/
def namedTBinder (tbs : List TBinder) (m tlen : Nat) : Option Nat → Option TBinder
  | none => tbs[m + (tbs.length - tlen)]?
  | some xi =>
    if m < xi then tbs[m + (tbs.length - tlen)]?
    else if m = xi then none
    else tbs[m - 1 + (tbs.length - tlen)]?

/-- The leaf `TApp (Var f) arg` of the body spine (`X` is `TVar n` here): `f` is annotated with a
type variable naming a spine type binder whose bound is `All bnd res`, and either `res` is
`TVar 0` (the result type is `arg`, compared covariantly) and `X` occurs rejected in `arg` at
polarity false, or that binder is at the top of the body spine with `bnd` exactly `X`, `arg` is
exactly `X`, and some free variable of `ty` is rejected at polarity false (the check of `arg`
against `bnd` fails). -/
def leafTAppRejected (tbs : List TBinder) (vbs : List VBinder) (ty : Typ) (n : Nat)
    (f : Nat) (arg : Typ) : Bool :=
  match vbs[f]? with
  | some (TVar m, _, tlen, xAt) =>
    match namedTBinder tbs m tlen xAt with
    | some (All _ res, _, xBound) =>
      (res == TVar 0 && occRejected (tbs.map (·.2.1)) ty false n arg) ||
        (xBound && arg == TVar n && freeRejected (tbs.map (·.2.1)) false 0 ty)
    | _ => false
  | _ => false

/-- The body spine of the redex (`X` is `TVar n` here, `ty` the type argument, `deep`: under a
`TAbs` of the body spine; `tbs` / `vbs` the spine binders, innermost first) shows `X` deeply in a
rejected position (see the module doc). -/
def bodyHit (ty : Typ) : List TBinder → List VBinder → Bool → Nat → Term → Bool
  | tbs, vbs, deep, n, Abs a b =>
    (deep && occRejected (tbs.map (·.2.1)) ty true n a) ||
      bodyHit ty tbs ((a, deep && typMentions n a && typHasFree 0 ty, tbs.length, some n) :: vbs) deep n b
  | tbs, vbs, deep, n, TAbs a b =>
    (deep && occRejected (tbs.map (·.2.1)) ty true n a) ||
      bodyHit ty ((a, nonVar a || (a == TVar n && nonVar ty), !deep && allBoundIs n a) :: tbs)
        vbs true (n + 1) b
  | _, vbs, _, _, Var i =>
    match vbs[i]? with
    | some (_, hit, _, _) => hit
    | none => false
  | tbs, vbs, deep, n, TApp (Var f) arg =>
    deep && leafTAppRejected tbs vbs ty n f arg
  | _, _, _, _, _ => false

/-- The outer spine of the input (`tbs` / `vbs` its binders, innermost first) ends in a redex
`TApp (TAbs _ body) ty` whose body spine shows the bug (`bodyHit`). -/
def spineHit : List TBinder → List VBinder → Term → Bool
  | tbs, vbs, Abs a b => spineHit tbs ((a, false, tbs.length, none) :: vbs) b
  | tbs, vbs, TAbs a b => spineHit ((a, nonVar a, false) :: tbs) vbs b
  | tbs, vbs, TApp (TAbs _ body) ty => bodyHit ty tbs vbs false 0 body
  | _, _, _ => false

/-- b(x): see the module doc. -/
def member (x : Input) : Bool := spineHit [] [] x.t


end SystemF.Claims.subst_typ_tabs_no_shift
