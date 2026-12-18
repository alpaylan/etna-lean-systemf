import EtnaLean.SystemF.Spec
/-!
# System F: the properties fail on the correct code by fuel

`prop_SinglePreserve` types the input with `getTyp 40` and the reduct with `typeCheck`, i.e.
`getTyp 1000` and then `subCheck 1000 Empty ty' ty`. `getTyp`'s fuel bounds only `promoteTVar` and
`subCheck`, so an annotation that is never compared is accepted at any depth, while `subCheck` spends
one unit of fuel per type constructor: `subCheck f e T T` with `T = Arr T₁ T₂` needs `f` larger than
`T`'s depth. A type beta step that leaves a deep annotation in place therefore turns a term that
`getTyp 40` accepts into a reduct whose final `subCheck 1000` runs out of fuel.

`fuelWitness n` is `(ΛX<:Top. λx:deepArr n. x) [Top]`, of type `deepArr n → deepArr n`; it steps to
`λx:deepArr n. x`, and `typeCheck` needs `n + 2` fuel to compare that type with itself. Both
properties are `some false` at `n = 999` and `some true` at `n = 998`.

The final `subCheck` is not the only place: `innerFuelWitness n` is
`(λg:Top. g) ((ΛX<:Top. λf:X→X. λy:X. f y) [deepArr n])`, of type `Top` (so the final `subCheck` is
cheap), and its reduct `λf:deepArr n→deepArr n. λy:deepArr n. f y` makes `getTyp 1000` compare
`deepArr n` with itself; both properties are `some false` at `n = 1000` and `some true` at
`n = 999`. Checked by `decide` (kernel
reduction; `maxRecDepth` raised for the elaborator's evaluation of the deep types).
-/

namespace SystemF.Lib.FuelCounterexample
open SystemF Typ Term SystemF.Impl SystemF.Spec

/-- `Arr Top (Arr Top (... Top))` with `n` arrows (depth `n + 1`). -/
def deepArr : Nat → Typ
  | 0 => Top
  | n + 1 => Arr Top (deepArr n)

/-- `(ΛX<:Top. λx:deepArr n. x) [Top]`. -/
def fuelWitness (n : Nat) : Term := TApp (TAbs Top (Abs (deepArr n) (Var 0))) Top

theorem prop_SinglePreserve_fuelWitness_999 : prop_SinglePreserve (fuelWitness 999) = some false := by
  set_option maxRecDepth 200000 in decide

theorem prop_MultiPreserve_fuelWitness_999 : prop_MultiPreserve (fuelWitness 999) = some false := by
  set_option maxRecDepth 200000 in decide

theorem prop_SinglePreserve_fuelWitness_998 : prop_SinglePreserve (fuelWitness 998) = some true := by
  set_option maxRecDepth 200000 in decide

theorem prop_MultiPreserve_fuelWitness_998 : prop_MultiPreserve (fuelWitness 998) = some true := by
  set_option maxRecDepth 200000 in decide

/-- `(λg:Top. g) ((ΛX<:Top. λf:X→X. λy:X. f y) [deepArr n])`. -/
def innerFuelWitness (n : Nat) : Term :=
  App (Abs Top (Var 0))
    (TApp (TAbs Top (Abs (Arr (TVar 0) (TVar 0)) (Abs (TVar 0) (App (Var 1) (Var 0))))) (deepArr n))

theorem prop_SinglePreserve_innerFuelWitness_1000 :
    prop_SinglePreserve (innerFuelWitness 1000) = some false := by
  set_option maxRecDepth 200000 in decide

theorem prop_MultiPreserve_innerFuelWitness_1000 :
    prop_MultiPreserve (innerFuelWitness 1000) = some false := by
  set_option maxRecDepth 200000 in decide

theorem prop_SinglePreserve_innerFuelWitness_999 :
    prop_SinglePreserve (innerFuelWitness 999) = some true := by
  set_option maxRecDepth 200000 in decide

theorem prop_MultiPreserve_innerFuelWitness_999 :
    prop_MultiPreserve (innerFuelWitness 999) = some true := by
  set_option maxRecDepth 200000 in decide

end SystemF.Lib.FuelCounterexample
