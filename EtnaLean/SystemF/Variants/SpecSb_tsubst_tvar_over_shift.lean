import EtnaLean.Prop
import EtnaLean.SystemF.Props
import EtnaLean.SystemF.Variants.SpecLibSb_tsubst_tvar_over_shift
import EtnaLean.SystemF.Variants.Sb_tsubst_tvar_over_shift
-- GENERATED from SystemF/Spec.lean over SystemF.Sb_tsubst_tvar_over_shift and SystemF.SpecLibSb_tsubst_tvar_over_shift, in namespace SystemF.SpecSb_tsubst_tvar_over_shift; kept for the proofs. Do not edit.
/-!
# ETNA System F: the properties

Port of `etna-rocq-systemf/Src/Spec.v` (`SinglePreserve` and `MultiPreserve`, 40 steps; the
input's type is `getTyp 40 Empty t`). They are stated over `Impl`, i.e. over whichever variant
is active there.
-/

namespace SystemF.SpecSb_tsubst_tvar_over_shift
open SystemF Typ Term SystemF.SpecLibSb_tsubst_tvar_over_shift SystemF.Sb_tsubst_tvar_over_shift Etna

def prop_SinglePreserve (t : Term) : Option Bool :=
  match getTyp 40 .Empty t with
  | none => none
  | some mty => some (mtypeCheck (pstep t) mty)

def prop_MultiPreserve (t : Term) : Option Bool :=
  match getTyp 40 .Empty t with
  | none => none
  | some mty => some (mtypeCheck (multistep 40 pstep t) mty)

/-- The variant's properties, for the runner and the strategies. -/
def props : Props where
  SinglePreserve := prop_SinglePreserve
  MultiPreserve := prop_MultiPreserve

end SystemF.SpecSb_tsubst_tvar_over_shift
