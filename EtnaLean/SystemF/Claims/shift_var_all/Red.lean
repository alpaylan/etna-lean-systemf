import EtnaLean.SystemF.Variants.Sb_shift_var_all
import EtnaLean.SystemF.Variants.Sf
/-!
# SystemF/shift_var_all: the local reduct `fromMaybe t (pstep t)`, by cases

`sRed t` (buggy code) and `fRed t` (base code) are the term `pstep` gives, or `t` itself when
`pstep t = none`. The equations below follow `pstep` clause by clause.
-/

namespace SystemF.Claims.shift_var_all
open SystemF Typ Term

/-- The buggy code's local reduct. -/
def sRed (t : Term) : Term := Sb_shift_var_all.fromMaybe t (Sb_shift_var_all.pstep t)

/-- The base code's local reduct. -/
def fRed (t : Term) : Term := Impl.fromMaybe t (Impl.pstep t)

theorem sRed_of_some {t t' : Term} (h : Sb_shift_var_all.pstep t = some t') : sRed t = t' := by
  simp only [sRed, h]; rfl

theorem sRed_var (y : Nat) : sRed (Var y) = Var y := rfl

theorem sRed_abs (T : Typ) (t : Term) : sRed (Abs T t) = Abs T (sRed t) := by
  simp only [sRed, Sb_shift_var_all.pstep.eq_1]
  cases Sb_shift_var_all.pstep t <;> rfl

theorem sRed_beta (T : Typ) (b a : Term) :
    sRed (App (Abs T b) a) = Sb_shift_var_all.subst (sRed b) 0 (sRed a) := by
  simp only [sRed, Sb_shift_var_all.pstep.eq_2]; rfl

theorem sRed_app {t1 : Term} (h1 : ∀ T b, t1 ≠ Abs T b) (t2 : Term) :
    sRed (App t1 t2) = App (sRed t1) (sRed t2) := by
  simp only [sRed, Sb_shift_var_all.pstep.eq_3 t1 t2 (fun T b h => h1 T b h)]
  cases Sb_shift_var_all.pstep t1 <;> cases Sb_shift_var_all.pstep t2 <;> rfl

theorem sRed_tabs (T : Typ) (t : Term) : sRed (TAbs T t) = TAbs T (sRed t) := by
  simp only [sRed, Sb_shift_var_all.pstep.eq_4]
  cases Sb_shift_var_all.pstep t <;> rfl

theorem sRed_tbeta (T : Typ) (t : Term) (U : Typ) :
    sRed (TApp (TAbs T t) U) = Sb_shift_var_all.substTyp (sRed t) 0 U := by
  simp only [sRed, Sb_shift_var_all.pstep.eq_5]; rfl

theorem sRed_tapp {t : Term} (h1 : ∀ T b, t ≠ TAbs T b) (U : Typ) :
    sRed (TApp t U) = TApp (sRed t) U := by
  simp only [sRed, Sb_shift_var_all.pstep.eq_6 t U (fun T b h => h1 T b h)]
  cases Sb_shift_var_all.pstep t <;> rfl

theorem fRed_var (y : Nat) : fRed (Var y) = Var y := rfl

theorem fRed_abs (T : Typ) (t : Term) : fRed (Abs T t) = Abs T (fRed t) := by
  simp only [fRed, Impl.pstep.eq_1]
  cases Impl.pstep t <;> rfl

theorem fRed_beta (T : Typ) (b a : Term) :
    fRed (App (Abs T b) a) = Impl.subst (fRed b) 0 (fRed a) := by
  simp only [fRed, Impl.pstep.eq_2]; rfl

theorem fRed_app {t1 : Term} (h1 : ∀ T b, t1 ≠ Abs T b) (t2 : Term) :
    fRed (App t1 t2) = App (fRed t1) (fRed t2) := by
  simp only [fRed, Impl.pstep.eq_3 t1 t2 (fun T b h => h1 T b h)]
  cases Impl.pstep t1 <;> cases Impl.pstep t2 <;> rfl

theorem fRed_tabs (T : Typ) (t : Term) : fRed (TAbs T t) = TAbs T (fRed t) := by
  simp only [fRed, Impl.pstep.eq_4]
  cases Impl.pstep t <;> rfl

theorem fRed_tbeta (T : Typ) (t : Term) (U : Typ) :
    fRed (TApp (TAbs T t) U) = Impl.substTyp (fRed t) 0 U := by
  simp only [fRed, Impl.pstep.eq_5]; rfl

theorem fRed_tapp {t : Term} (h1 : ∀ T b, t ≠ TAbs T b) (U : Typ) :
    fRed (TApp t U) = TApp (fRed t) U := by
  simp only [fRed, Impl.pstep.eq_6 t U (fun T b h => h1 T b h)]
  cases Impl.pstep t <;> rfl

end SystemF.Claims.shift_var_all
