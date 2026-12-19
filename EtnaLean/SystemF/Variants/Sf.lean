import EtnaLean.SystemF.Impl
/-!
# The correct code, as the proofs name it

`SystemF.Sf` is the base code, i.e. `SystemF.Impl` with no marauders variant active (main's
`EtnaLean/SystemF/Impl.lean`). Its definitions are exported from `SystemF.Impl` rather than copied,
so `SystemF.Sf.pstep` *is* `SystemF.Impl.pstep` and the correctness library `EtnaLean/SystemF/Lib/`
(stated over `SystemF.Impl`) applies to it directly.
-/
namespace SystemF.Sf
export SystemF.Impl (tshift shift shiftTyp tsubst subst substTyp fromMaybe pstep getVar getBound wfTyp wfTerm wfEnv ctxApp multistep isNF promoteTVar subCheck getTyp typeCheck)
end SystemF.Sf
