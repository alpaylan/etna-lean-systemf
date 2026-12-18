import EtnaLean.SystemF.Spec
import EtnaLean.SystemF.Strategies
/-!
# ETNA System F: the workload, for the runner

The workload has one variant, `active`: the code currently active in `Impl.lean`. The correct code
is active by default; `marauders set <mutant>` (or etna-cli, before it builds) activates a mutant.
-/

namespace SystemF

def workload : Etna.Workload where
  name := "SystemF"
  variants := ["active"]
  strategies := Strategies.strategies.map (·.name)
  tests v s := do
    if v != "active" then none
    let st ← Strategies.strategies.find? (·.name == s)
    pure (Strategies.tests st Spec.props)

end SystemF
