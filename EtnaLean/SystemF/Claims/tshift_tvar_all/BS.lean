import EtnaLean.SystemF.Claims.tshift_tvar_all.BSAC
import EtnaLean.SystemF.Claims.tshift_tvar_all.BSB
/-!
# SystemF/tshift_tvar_all: bug soundness

`member = famA [] t || famB [] t || famC t`. Families A and C give `Refuted .Empty t` (the reduct's
type is not below the input's, `BSAC.lean`), family B an untypable reduct (`BSB.lean`). Either way
the buggy `typeCheck` rejects the reduct, at every fuel; with `Valid` the property is `some false`.
-/

namespace SystemF.Claims.tshift_tvar_all
open SystemF Typ Term Env

/-- **BS**: on a valid member, P (on the buggy code) fails. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hv
  have hstep : ∃ t', Sb.pstep x.t = some t' ∧ Sb.typeCheck .Empty t' T = false := by
    simp only [member, Bool.or_eq_true] at hm
    rcases hm with (hA | hB) | hC
    · exact prop_false_of_refuted (famA_refuted x.t [] .Empty hA rfl) hT
    · obtain ⟨t', ht', hbad⟩ := famB_bad x.t [] hB .Empty rfl
      refine ⟨t', ht', ?_⟩
      simp [Sb_tshift_tvar_all.typeCheck, hbad.getTyp_none 1000]
    · exact prop_false_of_refuted (famC_refuted x.t .Empty hC) hT
  obtain ⟨t', ht', hfalse⟩ := hstep
  intro hP
  apply hP
  simp only [SpecSb_tshift_tvar_all.prop_SinglePreserve, hT, ht',
    SpecLibSb_tshift_tvar_all.mtypeCheck, hfalse]

end SystemF.Claims.tshift_tvar_all
