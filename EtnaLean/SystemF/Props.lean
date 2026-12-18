import EtnaLean.SystemF.Base
/-!
# ETNA System F: the properties of one variant, as a record
-/

namespace SystemF

structure Props where
  SinglePreserve : Term → Option Bool
  MultiPreserve : Term → Option Bool

end SystemF
