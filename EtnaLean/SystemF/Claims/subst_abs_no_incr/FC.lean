import EtnaLean.SystemF.Claims.subst_abs_no_incr.Pred
import EtnaLean.SystemF.Lib.FuelCounterexample
import EtnaLean.SystemF.Lib.Preserve
/-!
# SystemF/subst_abs_no_incr: fix correctness

* **FC as written** is refuted by fuel: `fcWitness 999` is a member of b (an outer `λ` with the
  `deepArr 999` annotation of `Lib/FuelCounterexample.lean`, around the member
  `λa:⊤→⊤. (λb:⊤→⊤. λc:⊤. b) a`, a case-(b) member: after the buggy step `b` reads `c : ⊤`, not a
  subtype of `⊤→⊤`) on which the base code's reduct check runs out of fuel 1000: `subCheck 1000`
  must compare `deepArr 999` with itself under one arrow. At depth 998 the same term passes
  (`fcWitness_998_Pf`), so the failure is fuel only. b does not look at the outer binder.
* **FC modulo fuel** holds for every input, member or not (`Lib.pstep_preserves_mod_fuel`); b plays
  no role in it.
-/

namespace SystemF.Claims.subst_abs_no_incr.FC
open SystemF Typ Term SystemF.Claims.subst_abs_no_incr SystemF.Lib.FuelCounterexample

/-- `λd:deepArr n. λa:⊤→⊤. (λb:⊤→⊤. λc:⊤. b) a`. -/
def fcWitness (n : Nat) : Input :=
  ⟨Abs (deepArr n) (Abs (Arr Top Top) (App (Abs (Arr Top Top) (Abs Top (Var 1))) (Var 0)))⟩

/-- **FC as written: REFUTED** (by fuel). -/
theorem fc_refuted : Valid (fcWitness 999) ∧ member (fcWitness 999) = true ∧ ¬ Pf (fcWitness 999) := by
  unfold Valid Pf Etna.Holds
  set_option maxRecDepth 200000 in decide

/-- One arrow less deep, the same member passes the base property. -/
theorem fcWitness_998_Pf :
    Valid (fcWitness 998) ∧ member (fcWitness 998) = true ∧ Pf (fcWitness 998) := by
  unfold Valid Pf Etna.Holds
  set_option maxRecDepth 200000 in decide

/-- **FC modulo fuel** (RESTRICTED): on every valid member, the base reduct type-checks at the
input's base type at every large enough fuel. This holds for every input; b is not used. -/
theorem fc_mod_fuel : ∀ x, Valid x → member x = true → ∀ ty t',
    Sf.getTyp 40 .Empty x.t = some ty → Sf.pstep x.t = some t' →
    ∃ N, ∀ n, N ≤ n → Lib.typeCheckN n .Empty t' ty = true :=
  fun x _ _ ty t' hty hst => Lib.pstep_preserves_mod_fuel 40 x.t t' ty hty hst

end SystemF.Claims.subst_abs_no_incr.FC
