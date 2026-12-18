import EtnaLean.SystemF.Lib.FuelCounterexample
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
