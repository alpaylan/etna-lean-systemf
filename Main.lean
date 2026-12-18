import EtnaLean.SystemF.Registry
import EtnaLean.Runner

def main (args : List String) : IO UInt32 := Etna.runMain [SystemF.workload] args
