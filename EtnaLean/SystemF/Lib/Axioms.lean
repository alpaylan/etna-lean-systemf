import EtnaLean.SystemF.Lib.FuelCounterexample
import EtnaLean.SystemF.Lib.Summary
/-!
# Axioms of the System F correctness library

Every statement below must depend on a subset of `propext`, `Classical.choice`, `Quot.sound`.
Check with `lake lean EtnaLean/SystemF/Lib/Axioms.lean` (not part of the build).
-/

-- Fuel counterexample: the properties fail on the correct code
#print axioms SystemF.Lib.FuelCounterexample.prop_SinglePreserve_fuelWitness_999
#print axioms SystemF.Lib.FuelCounterexample.prop_MultiPreserve_fuelWitness_999
#print axioms SystemF.Lib.FuelCounterexample.prop_SinglePreserve_fuelWitness_998
#print axioms SystemF.Lib.FuelCounterexample.prop_MultiPreserve_fuelWitness_998
#print axioms SystemF.Lib.FuelCounterexample.prop_SinglePreserve_innerFuelWitness_1000
#print axioms SystemF.Lib.FuelCounterexample.prop_MultiPreserve_innerFuelWitness_1000
#print axioms SystemF.Lib.FuelCounterexample.prop_SinglePreserve_innerFuelWitness_999
#print axioms SystemF.Lib.FuelCounterexample.prop_MultiPreserve_innerFuelWitness_999
-- Type syntax (tshift / tsubst) (Lib/Typ.lean)
#print axioms SystemF.Lib.tshift_tvar
#print axioms SystemF.Lib.tsubst_tvar
#print axioms SystemF.Lib.tsize_pos
#print axioms SystemF.Lib.tcl_mono
#print axioms SystemF.Lib.tcl_tshift
#print axioms SystemF.Lib.tcl_tsubst
#print axioms SystemF.Lib.tshift_tshift
#print axioms SystemF.Lib.tsubst_tshift_cancel
#print axioms SystemF.Lib.tshift_tsubst_le
#print axioms SystemF.Lib.tshift_tsubst_ge
#print axioms SystemF.Lib.tsubst_tsubst
-- Environments (Lib/Env.lean)
#print axioms SystemF.Lib.getBound_isSome
#print axioms SystemF.Lib.wfTyp_eq
#print axioms SystemF.Lib.wfTyp_tvar
#print axioms SystemF.Lib.getBound_wf
#print axioms SystemF.Lib.getVar_wf
#print axioms SystemF.Lib.wfTyp_ebound_iff
-- Fuel-free relations: soundness and completeness (Lib/Rel.lean)
#print axioms SystemF.Lib.wfTyp_tvar_of_getBound
#print axioms SystemF.Lib.Sub.wf
#print axioms SystemF.Lib.Promote.wf
#print axioms SystemF.Lib.Typed.wf
#print axioms SystemF.Lib.sub_of_subCheck
#print axioms SystemF.Lib.promote_of_promoteTVar
#print axioms SystemF.Lib.typed_of_getTyp
#print axioms SystemF.Lib.subCheck_of_sub
#print axioms SystemF.Lib.promoteTVar_of_promote
#print axioms SystemF.Lib.getTyp_of_typed
-- Weakening (Lib/Shift.lean)
#print axioms SystemF.Lib.shift_var
#print axioms SystemF.Lib.InsB.nb_eq
#print axioms SystemF.Lib.InsB.wfTyp
#print axioms SystemF.Lib.InsB.wfEnv
#print axioms SystemF.Lib.InsB.getBound_lt
#print axioms SystemF.Lib.InsB.getBound_ge
#print axioms SystemF.Lib.InsB.getBound_tshift
#print axioms SystemF.Lib.InsB.getVar
#print axioms SystemF.Lib.Sub.weakenB
#print axioms SystemF.Lib.tshift_ne_tvar
#print axioms SystemF.Lib.Promote.weakenB
#print axioms SystemF.Lib.Typed.weakenB
#print axioms SystemF.Lib.InsV.getBound
#print axioms SystemF.Lib.InsV.nb_eq
#print axioms SystemF.Lib.InsV.wfTyp_eq
#print axioms SystemF.Lib.InsV.wfEnv_iff
#print axioms SystemF.Lib.InsV.getVar_lt
#print axioms SystemF.Lib.InsV.getVar_ge
#print axioms SystemF.Lib.Sub.weakenV
#print axioms SystemF.Lib.Sub.strengthen
#print axioms SystemF.Lib.Promote.weakenV
#print axioms SystemF.Lib.Promote.strengthen
#print axioms SystemF.Lib.Typed.weakenV
-- Reflexivity, transitivity, narrowing (Lib/SubTrans.lean)
#print axioms SystemF.Lib.Sub.reflex
#print axioms SystemF.Lib.NarrowB.nb_eq
#print axioms SystemF.Lib.NarrowB.wfTyp_eq
#print axioms SystemF.Lib.NarrowB.wfEnv_of
#print axioms SystemF.Lib.NarrowB.getBound_ne
#print axioms SystemF.Lib.NarrowB.getBound_eq
#print axioms SystemF.Lib.narrowAt_of_transAt
#print axioms SystemF.Lib.transAt_of_lt
#print axioms SystemF.Lib.trans_narrow
#print axioms SystemF.Lib.Sub.trans
#print axioms SystemF.Lib.Sub.narrow
-- Substitution (Lib/Subst.lean)
#print axioms SystemF.Lib.subst_var
#print axioms SystemF.Lib.Promote.sub
#print axioms SystemF.Lib.Sub.arr_inv
#print axioms SystemF.Lib.Sub.all_inv
#print axioms SystemF.Lib.Typed.app_sub
#print axioms SystemF.Lib.SubstB.nb_eq
#print axioms SystemF.Lib.SubstB.wfP
#print axioms SystemF.Lib.SubstB.wfTyp
#print axioms SystemF.Lib.SubstB.wfEnv_of
#print axioms SystemF.Lib.tsubst_tshift_zero
#print axioms SystemF.Lib.SubstB.getVar
#print axioms SystemF.Lib.SubstB.getBound_ne
#print axioms SystemF.Lib.SubstB.getBound_eq
#print axioms SystemF.Lib.Sub.substB
#print axioms SystemF.Lib.Sub.subst0
#print axioms SystemF.Lib.Typed.tapp_sub
#print axioms SystemF.Lib.Sub.strengthen0
#print axioms SystemF.Lib.Typed.substB
#print axioms SystemF.Lib.Typed.weakenV0
#print axioms SystemF.Lib.Typed.substV
#print axioms SystemF.Lib.Typed.subst0
#print axioms SystemF.Lib.Typed.substB0
-- Preservation and the properties modulo fuel (Lib/Preserve.lean)
#print axioms SystemF.Lib.Typed.abs_inv
#print axioms SystemF.Lib.Typed.tabs_inv
#print axioms SystemF.Lib.Sub.arr_arr_inv
#print axioms SystemF.Lib.Sub.all_all_inv
#print axioms SystemF.Lib.Promote.arr_eq
#print axioms SystemF.Lib.Promote.all_eq
#print axioms SystemF.Lib.pstep_abs_some
#print axioms SystemF.Lib.pstep_tabs_some
#print axioms SystemF.Lib.pstep_app_some
#print axioms SystemF.Lib.pstep_tapp_some
#print axioms SystemF.Lib.fromMaybe_ok
#print axioms SystemF.Lib.fromMaybe_abs_body
#print axioms SystemF.Lib.fromMaybe_tabs_body
#print axioms SystemF.Lib.Typed.preserve_pstep
#print axioms SystemF.Lib.Typed.preserve_multistep
#print axioms SystemF.Lib.typeCheck_eq_typeCheckN
#print axioms SystemF.Lib.typeCheckN_of_typed
#print axioms SystemF.Lib.pstep_preserves_mod_fuel
#print axioms SystemF.Lib.multistep_preserves_mod_fuel
#print axioms SystemF.Lib.exists_gt_of_eventually
#print axioms SystemF.Lib.prop_SinglePreserve_false_fuel
#print axioms SystemF.Lib.prop_MultiPreserve_false_fuel
-- Summary (Lib/Summary.lean)
#print axioms SystemF.Lib.singlePreserve_refuted
#print axioms SystemF.Lib.multiPreserve_refuted
