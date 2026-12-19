import EtnaLean.SystemF.Variants.Sb_subst_typ_tabs_no_shift
-- GENERATED from SystemF/SpecLib.lean over SystemF.Sb_subst_typ_tabs_no_shift (instead of SystemF.Impl), in namespace SystemF.SpecLibSb_subst_typ_tabs_no_shift; kept for the proofs. Do not edit.
/-!
# ETNA System F: the specification helpers

The helpers of `etna-rocq-systemf/Src/Spec.v`: `mtypeCheck` and `sizeF`. `mtypeCheck` calls
`Impl.typeCheck`, i.e. the active code's type checker (as in Rocq, where the type checker is part
of `Impl.v`).
-/

namespace SystemF.SpecLibSb_subst_typ_tabs_no_shift
open SystemF Typ Term Env SystemF.Sb_subst_typ_tabs_no_shift

/-- The reduct `t` (if any) type-checks in the empty environment at a subtype of `ty`. -/
def mtypeCheck (t : Option Term) (ty : Typ) : Bool :=
  match t with
  | some t' => typeCheck .Empty t' ty
  | none => true

def sizeF : Term → Nat
  | Abs _ t => 1 + sizeF t
  | App t1 t2 => 1 + sizeF t1 + sizeF t2
  | TAbs _ t => 1 + sizeF t
  | TApp t _ => 1 + sizeF t
  | _ => 1

end SystemF.SpecLibSb_subst_typ_tabs_no_shift
