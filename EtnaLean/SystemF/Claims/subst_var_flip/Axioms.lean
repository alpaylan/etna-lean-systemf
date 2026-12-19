import EtnaLean.SystemF.Claims.subst_var_flip.Claims
/-! Axioms of the subst_var_flip claims: `lake lean EtnaLean/SystemF/Claims/subst_var_flip/Axioms.lean`.
Each must be a subset of `propext`, `Classical.choice`, `Quot.sound`. -/

open SystemF.Claims.subst_var_flip in
section
#print axioms claim_BS
#print axioms claim_FC_as_written_refuted
#print axioms claim_FC_mod_fuel
#print axioms fix_correctness_of_fuel_stable
#print axioms claim_FS_step_refuted
#print axioms claim_FS_checker
#print axioms claim_FS_refuted
#print axioms claim_member_step_differs
#print axioms FS.fsStepWitness_P
#print axioms FS.P_iff_verdict
#print axioms FS.Pf_iff_verdict
#print axioms FS.gapWitness_P
#print axioms FS.gapWitness_Pf
#print axioms FS.gapWitness_not_member
#print axioms FS.gapWitness_valid
#print axioms FS.pstep_eq_of_agree
#print axioms FS.compensationWitness_not_agree
#print axioms FS.compensationWitness_steps_equal
#print axioms FS.compensationWitness_not_member
#print axioms FS.compensationWitness_valid
end
