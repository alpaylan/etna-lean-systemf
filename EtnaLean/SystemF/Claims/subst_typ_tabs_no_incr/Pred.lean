import EtnaLean.SystemF.Variants.Sb_subst_typ_tabs_no_incr
import EtnaLean.SystemF.Variants.SpecSb_subst_typ_tabs_no_incr
import EtnaLean.SystemF.Variants.SpecSf
/-!
# SystemF/subst_typ_tabs_no_incr: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred_systemf.py` (ephyra-mono, `experiments/semantic-diff/etna-lean`)
from the blind packet `blind-lean/SYSTEMF/subst_typ_tabs_no_incr/` (`Packet/Claim.lean` and `Packet/Pred.lean`). The
packet's `SystemF.Impl` is `SystemF.Sb_subst_typ_tabs_no_incr` here (the type checker is part of the code under test:
`Valid` and `member` use the buggy checker). `P` is the property on the buggy code
(`SpecSb_subst_typ_tabs_no_incr`), `Pf` the same property on the base code (`SpecSf`, whose input type and
reduct check use the base checker). b is `member`.
-/

namespace SystemF.Claims.subst_typ_tabs_no_incr
open SystemF Typ Term Env SystemF.Sb_subst_typ_tabs_no_incr SystemF.SpecLibSb_subst_typ_tabs_no_incr Etna

structure Input where
  t : Term
  deriving Repr

/-- Only valid inputs are classified (on the buggy type checker). -/
def Valid (x : Input) : Prop := (getTyp 40 .Empty x.t).isSome = true

section
open SystemF.SpecSb_subst_typ_tabs_no_incr
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

section
open SystemF.SpecSf
/-- The property P, on the base code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.t)
end

/-! ## The blind predicate (verbatim) -/

/-- `hitTyp okLeft d k S`: the annotation `S`, sitting `d ≥ 1` type abstractions deep inside the
body of an instantiated type abstraction, contains (under `k` quantifiers of `S` itself) a type
variable occurrence that is provably not a subtype in the direction `subCheck` will ask for.
`okLeft` is the polarity of the position: `true` when preservation needs "intended <: actual"
there (an argument / bound position), `false` when it needs "actual <: intended" (a result
position). Relative to the annotation's own scope (`j = n - k`):
- with `okLeft`, `1 ≤ j ≤ d`: a variable bound by an enclosing nested type abstraction other than
  the innermost one, or by the instantiated abstraction itself (`j = d`);
- without `okLeft`, `j = 0`: the variable bound by the innermost enclosing nested type
  abstraction.
Arrow domains and quantifier bounds flip the polarity. -/
def hitTyp (okLeft : Bool) (d k : Nat) : Typ → Bool
  | .Top => false
  | .TVar n => if n < k then false
      else if okLeft then (1 ≤ n - k && n - k ≤ d) else n - k == 0
  | .Arr p q => hitTyp (!okLeft) d k p || hitTyp okLeft d k q
  | .All p q => hitTyp (!okLeft) d k p || hitTyp okLeft d (k + 1) q

/-- The annotation (and the number of type abstractions `d` it sits under, inside the
instantiated body) of the `i`-th innermost term binder in `xs` (innermost first). -/
def lookupAnn : List (Typ × Nat) → Nat → Option (Typ × Nat)
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: as, i + 1 => lookupAnn as i

/-- `headElims t`: `t` is a chain of applications and type applications whose head is the
variable `i`; returns `i` and the eliminations from the head outwards (`true`: an application,
`false`: a type application). -/
def headElims : Term → Option (Nat × List Bool)
  | .Var i => some (i, [])
  | .App f _ => (headElims f).map fun (i, es) => (i, es ++ [true])
  | .TApp f _ => (headElims f).map fun (i, es) => (i, es ++ [false])
  | _ => none

/-- `appBlocked pa`: `pa`, the promotion of the instantiation's type argument, is `Top` or a
quantifier, so a variable of that type cannot be applied. -/
def appBlocked : Option Typ → Bool
  | some .Top => true
  | some (.All _ _) => true
  | _ => false

/-- `tappBlocked pa`: `pa`, the promotion of the instantiation's type argument, is `Top` or an
arrow, so a variable of that type cannot be type-applied. -/
def tappBlocked : Option Typ → Bool
  | some .Top => true
  | some (.Arr _ _) => true
  | _ => false

/-- `topResult pa app`: eliminating (by an application if `app`, else by a type application) a
term of type `pa`, the promotion of the instantiation's type argument, yields `Top`: `pa` is
`Arr _ Top` (application) or `All _ Top` (type application). -/
def topResult : Option Typ → Bool → Bool
  | some (.Arr _ .Top), true => true
  | some (.All _ .Top), false => true
  | _, _ => false

/-- `notTop ty`: the input's type at the end of the binder chain is known and is not `Top`. -/
def notTop : Option Typ → Bool
  | some .Top => false
  | some _ => true
  | none => false

/-- The input's type one binder further in: the codomain of an arrow or the body of a
quantifier (`none` if it is neither). -/
def peelTyp : Option Typ → Option Typ
  | some (.Arr _ r) => some r
  | some (.All _ r) => some r
  | _ => none

/-- `elimHit pa d tailNotTop s es`: a variable whose annotation is `s` (sitting `d ≥ 1` type
abstractions deep inside the instantiated body; `pa` is the promotion of the instantiation's type
argument in the environment of the instantiation) is eliminated by `es` (head outwards), and
`tailNotTop` says the input's type at that elimination chain is not `Top`. Following the codomains
of `s` through the applications, either
- the eliminated type is the variable `TVar 0` of the innermost enclosing nested type
  abstraction, and `pa` is of the wrong form for that elimination (`appBlocked` /
  `tappBlocked`), or that elimination is the last one, eliminating `pa` gives `Top`
  (`topResult`) and `tailNotTop`; or
- the final result type has a `hitTyp` occurrence in result position. -/
def elimHit (pa : Option Typ) (d : Nat) (tailNotTop : Bool) : Typ → List Bool → Bool
  | s, [] => hitTyp false d 0 s
  | .Arr _ q, true :: es => elimHit pa d tailNotTop q es
  | .TVar 0, true :: es => appBlocked pa || (es.isEmpty && tailNotTop && topResult pa true)
  | .TVar 0, false :: es => tappBlocked pa || (es.isEmpty && tailNotTop && topResult pa false)
  | _, _ => false

/-- `spineHit pa d xs ty b`: `b` is the body of a type abstraction whose type argument promotes to
`pa`, entered through a chain of binders (`Abs` / `TAbs`) of which `d` are type abstractions; `xs`
holds the annotations of the term binders of the chain, innermost first, each with the number of
the chain's type abstractions above it; `ty` is the input's type at `b` (read off the input's
type through the binders above). Holds if some annotation or bound of the chain sitting under at
least one type abstraction of the chain has a `hitTyp` occurrence in argument position, or the
chain ends in an elimination chain headed by a variable bound by one of its term binders whose
annotation sits under at least one type abstraction of the chain and satisfies `elimHit`. -/
def spineHit (pa : Option Typ) (d : Nat) (xs : List (Typ × Nat)) (ty : Option Typ) : Term → Bool
  | .Abs s t => (1 ≤ d && hitTyp true d 0 s) || spineHit pa d ((s, d) :: xs) (peelTyp ty) t
  | .TAbs s t => (1 ≤ d && hitTyp true d 0 s) || spineHit pa (d + 1) xs (peelTyp ty) t
  | t => match headElims t with
    | some (i, es) => match lookupAnn xs i with
      | some (s, ds) => 1 ≤ ds && elimHit pa ds (notTop ty) s es
      | none => false
    | none => false

/-- `redexHit e ty t`: `t` (in the environment `e` of the input's binders above it, with the
input's type `ty` at `t`) is, below a chain of binders, a type application of a type abstraction
`TApp (TAbs B body) a` whose `body` satisfies `spineHit (promoteTVar 40 e' a)`, `e'` being the
environment of the instantiation. -/
def redexHit (e : Env) (ty : Option Typ) : Term → Bool
  | .Abs s t => redexHit (.EVar e s) (peelTyp ty) t
  | .TAbs s t => redexHit (.EBound e s) (peelTyp ty) t
  | .TApp (.TAbs _ body) a => spineHit (promoteTVar 40 e a) 0 [] ty body
  | _ => false

/-- b(x): see `redexHit`; the input's type is the one the type checker gives the input. -/
def member (x : Input) : Bool := redexHit .Empty (getTyp 40 .Empty x.t) x.t


end SystemF.Claims.subst_typ_tabs_no_incr
