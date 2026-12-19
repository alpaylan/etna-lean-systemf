import EtnaLean.SystemF.Claims.subst_var_no_decr.Claims
/-!
# Axioms of the subst_var_no_decr claims

Each must be within `propext`, `Classical.choice`, `Quot.sound`. Check with
`lake lean EtnaLean/SystemF/Claims/subst_var_no_decr/Axioms.lean`.
-/

open SystemF.Claims.subst_var_no_decr

#print axioms bug_soundness
#print axioms fc_refuted
#print axioms fc_mod_fuel
#print axioms fc_of_fuel_saturated
#print axioms fs_step_refuted
#print axioms fs_checker
#print axioms fs_refuted
#print axioms fsWitness_P
#print axioms fs_of_redexBodiesClosed
#print axioms member_not_redexBodiesClosed
#print axioms prop_eq_of_pstep_eq
#print axioms P_iff_Pf_of_redexBodiesClosed
#print axioms redexBodiesClosed_not_exact
#print axioms wrongBinderWitness_not_P
#print axioms getTyp_eq
#print axioms typeCheck_eq
