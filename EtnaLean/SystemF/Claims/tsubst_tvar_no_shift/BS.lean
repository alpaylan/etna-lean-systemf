import EtnaLean.SystemF.Claims.tsubst_tvar_no_shift.Pred
import EtnaLean.SystemF.Claims.tsubst_tvar_no_shift.Bridge
import EtnaLean.SystemF.Lib.Rel
/-!
# SystemF/tsubst_tvar_no_shift: bug soundness

A member has a redex, so `pstep` returns a reduct; its type `T` (from `getTyp 40`) has a dangling
type variable. P checks the reduct with `typeCheck`, which ends in `subCheck 1000 .Empty ty' T`;
`subCheck` is unchanged by the mutation (`subCheck_eq`), and a successful `subCheck` in `e` needs
both types well formed in `e` (`Lib.sub_of_subCheck`, `Lib.Sub.wf`), i.e. closed under
`Lib.nb e` type variables (`Lib.wfTyp_eq`). In `.Empty` that contradicts the dangling variable.
-/

namespace SystemF.Claims.tsubst_tvar_no_shift
open SystemF Typ Term Env

/-- b's `typScoped` is the library's closedness `Lib.tcl`. -/
theorem typScoped_eq_tcl (T : Typ) (n : Nat) : typScoped T n = Lib.tcl n T := by
  induction T generalizing n <;> simp [typScoped, Lib.tcl, *]

/-- A term with a redex steps (on the buggy code). -/
theorem pstep_isSome_of_hasRedex (t : Term) (h : hasRedex t = true) :
    (Sb.pstep t).isSome = true := by
  induction t with
  | Var _ => simp [hasRedex] at h
  | Abs ty b ih =>
    obtain ⟨b', hb⟩ := Option.isSome_iff_exists.mp (ih (by simpa [hasRedex] using h))
    rw [Sb_tsubst_tvar_no_shift.pstep.eq_1, hb]; rfl
  | TAbs ty b ih =>
    obtain ⟨b', hb⟩ := Option.isSome_iff_exists.mp (ih (by simpa [hasRedex] using h))
    rw [Sb_tsubst_tvar_no_shift.pstep.eq_4, hb]; rfl
  | App t1 t2 ih1 ih2 =>
    by_cases habs : ∃ a b, t1 = Abs a b
    · obtain ⟨a, b, rfl⟩ := habs
      rw [Sb_tsubst_tvar_no_shift.pstep.eq_2]; rfl
    · have hne : ∀ a b, t1 ≠ Abs a b := fun a b hab => habs ⟨a, b, hab⟩
      rw [Sb_tsubst_tvar_no_shift.pstep.eq_3 _ _ (fun a b hab => hne a b hab)]
      have h' : hasRedex t1 = true ∨ hasRedex t2 = true := by
        cases t1 <;> simp_all [hasRedex]
      rcases h' with h' | h'
      · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (ih1 h')
        rw [hu]; split <;> simp_all
      · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (ih2 h')
        rw [hu]; split <;> simp_all
  | TApp t ty ih =>
    by_cases habs : ∃ a b, t = TAbs a b
    · obtain ⟨a, b, rfl⟩ := habs
      rw [Sb_tsubst_tvar_no_shift.pstep.eq_5]; rfl
    · have hne : ∀ a b, t ≠ TAbs a b := fun a b hab => habs ⟨a, b, hab⟩
      rw [Sb_tsubst_tvar_no_shift.pstep.eq_6 _ _ (fun a b hab => hne a b hab)]
      have h' : hasRedex t = true := by cases t <;> simp_all [hasRedex]
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (ih h')
      rw [hu]; rfl

/-- A successful (unchanged) `subCheck` in the empty environment needs a closed supertype. -/
theorem tcl_of_subCheck_empty {n : Nat} {S T : Typ} (h : Sb.subCheck n .Empty S T = true) :
    Lib.tcl 0 T = true := by
  rw [subCheck_eq] at h
  have := (Lib.sub_of_subCheck h).wf.2.2
  rwa [Lib.wfTyp_eq] at this

/-- **BS**: on a valid member, P (on the buggy code) fails. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hv
  simp only [member, typeHasFreeTVar, Bool.and_eq_true] at hm
  simp only [hT] at hm
  obtain ⟨hr, hfree⟩ := hm
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp (pstep_isSome_of_hasRedex _ hr)
  intro hP
  simp only [P, Etna.Holds] at hP
  apply hP
  simp only [SpecSb_tsubst_tvar_no_shift.prop_SinglePreserve]
  simp only [hT, ht', SpecLibSb_tsubst_tvar_no_shift.mtypeCheck, Sb_tsubst_tvar_no_shift.typeCheck,
    Option.some.injEq]
  split
  · rename_i ty' _
    cases hs : Sb.subCheck 1000 .Empty ty' T with
    | false => rfl
    | true =>
      have := tcl_of_subCheck_empty hs
      rw [typScoped_eq_tcl, this] at hfree
      simp at hfree
  · rfl

end SystemF.Claims.tsubst_tvar_no_shift
