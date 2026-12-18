import Basalt.PBT.Property
import EtnaLean.Runner
import EtnaLean.SystemF.Props
import BasaltSystemF.Gen
/-!
# ETNA System F: the workload's properties as Basalt properties

As etna-lean-stlc's `BasaltStlc.Props`: `property gT f` draws the one `Term` argument from `gT`,
then evaluates the workload's property `f` (a field of `Props`): `none` is `assume false` (a
discard), `some b` is `check b`. A failure's message is the JSON array of the input's `repr`, written
as `Etna.runMain` writes its `counterexample`.
-/

namespace BasaltSystemF
open SystemF Basalt.PBT

/-- A Basalt term generator, usable at any interpretation. -/
abbrev TermGen := (G : Type → Type) → [Gen G] → G Term

/-- A strategy: a named term generator, and the `size` the runner reports for it. -/
structure Strategy where
  name : String
  gen : TermGen
  size : Nat

/-- The size `basaltTypedSized` runs at: the depth of the workload's `bespoke`
(`genExactTyp 5 Empty`, `genExactTerm 5 Empty`). -/
def sizedDepth : Nat := 5

def basaltTypedSized : Strategy :=
  ⟨"basaltTypedSized", fun G _ => (genTypedSized : WithSize G Term).run sizedDepth, sizedDepth⟩

/-- The one Basalt strategy (no unbounded `basaltTyped`, unlike STLC: see the README). -/
def strategies : List Strategy := [basaltTypedSized]

/-- The property's result as a Basalt test: `none` discards, `some b` checks `b`. -/
def verdict [Gen G] (r : Option Bool) (inputs : Unit → List String) : PropM G Unit :=
  match r with
  | none => assume false
  | some b => check b ⟨fun _ => "[" ++ ", ".intercalate ((inputs ()).map Etna.jsonStr) ++ "]"⟩

/-- The property `f` as a Basalt property, its one `Term` argument drawn from `gT` (and nothing
else drawn, so the runner can draw the input again from the same state to shrink it). -/
def property (gT : TermGen) (f : Term → Option Bool) : Property := fun G _ => do
  let t ← generate (gT G)
  verdict (f t) fun _ => [reprStr t]

/-- One variant's properties `p`, by name. -/
def props (p : Props) : List (String × (Term → Option Bool)) :=
  [("SinglePreserve", p.SinglePreserve), ("MultiPreserve", p.MultiPreserve)]

end BasaltSystemF
