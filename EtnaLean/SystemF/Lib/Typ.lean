import EtnaLean.SystemF.Impl
/-!
# System F: syntactic facts about types (`tshift`, `tsubst`)

Equation lemmas with the cutoffs written `k + 1` (the code writes `1 + k`), closedness `tcl n T`
(every free type variable of `T` is below `n`), the size of a type, and the commutation laws of
`tshift` and `tsubst` (de Bruijn, as in Vouillon's POPLmark solution).
-/

namespace SystemF.Lib
open SystemF Typ SystemF.Impl

/-! ## Equation lemmas -/

@[simp] theorem tshift_top (k : Nat) : tshift k Top = Top := rfl

theorem tshift_tvar (k y : Nat) :
    tshift k (TVar y) = if k ≤ y then TVar (y + 1) else TVar y := by
  simp only [tshift, Nat.add_comm]

@[simp] theorem tshift_arr (k : Nat) (a b : Typ) :
    tshift k (Arr a b) = Arr (tshift k a) (tshift k b) := rfl

@[simp] theorem tshift_all (k : Nat) (a b : Typ) :
    tshift k (All a b) = All (tshift k a) (tshift (k + 1) b) := by
  simp only [tshift, Nat.add_comm]

@[simp] theorem tsubst_top (k : Nat) (P : Typ) : tsubst Top k P = Top := rfl

theorem tsubst_tvar (y k : Nat) (P : Typ) :
    tsubst (TVar y) k P = if y < k then TVar y else if y = k then P else TVar (y - 1) := rfl

@[simp] theorem tsubst_arr (a b : Typ) (k : Nat) (P : Typ) :
    tsubst (Arr a b) k P = Arr (tsubst a k P) (tsubst b k P) := rfl

@[simp] theorem tsubst_all (a b : Typ) (k : Nat) (P : Typ) :
    tsubst (All a b) k P = All (tsubst a k P) (tsubst b (k + 1) (tshift 0 P)) := by
  simp only [tsubst, Nat.add_comm]

/-! ## Closedness and size -/

/-- Every free type variable of the type is below `n`. -/
def tcl : Nat → Typ → Bool
  | _, Top => true
  | n, TVar x => decide (x < n)
  | n, Arr a b => tcl n a && tcl n b
  | n, All a b => tcl n a && tcl (n + 1) b

/-- The number of type constructors. -/
def tsize : Typ → Nat
  | Top => 1
  | TVar _ => 1
  | Arr a b => tsize a + tsize b + 1
  | All a b => tsize a + tsize b + 1

theorem tsize_pos (T : Typ) : 0 < tsize T := by
  cases T <;> simp only [tsize] <;> omega

@[simp] theorem tsize_tshift (k : Nat) (T : Typ) : tsize (tshift k T) = tsize T := by
  induction T generalizing k with
  | Top => rfl
  | TVar y => rw [tshift_tvar]; split <;> rfl
  | Arr a b iha ihb => simp only [tshift_arr, tsize, iha, ihb]
  | All a b iha ihb => simp only [tshift_all, tsize, iha, ihb]

theorem tcl_mono {n m : Nat} {T : Typ} (h : tcl n T = true) (hnm : n ≤ m) : tcl m T = true := by
  induction T generalizing n m with
  | Top => rfl
  | TVar y => simp only [tcl, decide_eq_true_eq] at h ⊢; omega
  | Arr a b iha ihb =>
    simp only [tcl, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1 hnm, ihb h.2 hnm⟩
  | All a b iha ihb =>
    simp only [tcl, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1 hnm, ihb h.2 (by omega)⟩

theorem tcl_tshift {n k : Nat} {T : Typ} (h : tcl n T = true) (hk : k ≤ n) :
    tcl (n + 1) (tshift k T) = true := by
  induction T generalizing n k with
  | Top => rfl
  | TVar y =>
    simp only [tcl, decide_eq_true_eq] at h
    rw [tshift_tvar]; split <;> simp only [tcl, decide_eq_true_eq] <;> omega
  | Arr a b iha ihb =>
    simp only [tcl, Bool.and_eq_true, tshift_arr] at h ⊢
    exact ⟨iha h.1 hk, ihb h.2 hk⟩
  | All a b iha ihb =>
    simp only [tcl, Bool.and_eq_true, tshift_all] at h ⊢
    exact ⟨iha h.1 hk, ihb h.2 (by omega)⟩

theorem tcl_tsubst {n k : Nat} {T P : Typ} (h : tcl (n + 1) T = true) (hk : k ≤ n)
    (hP : tcl n P = true) : tcl n (tsubst T k P) = true := by
  induction T generalizing n k P with
  | Top => rfl
  | TVar y =>
    simp only [tcl, decide_eq_true_eq] at h
    rw [tsubst_tvar]
    split
    · simp only [tcl, decide_eq_true_eq]; omega
    · split
      · exact hP
      · simp only [tcl, decide_eq_true_eq]; omega
  | Arr a b iha ihb =>
    simp only [tcl, Bool.and_eq_true, tsubst_arr] at h ⊢
    exact ⟨iha h.1 hk hP, ihb h.2 hk hP⟩
  | All a b iha ihb =>
    simp only [tcl, Bool.and_eq_true, tsubst_all] at h ⊢
    exact ⟨iha h.1 hk hP, ihb h.2 (by omega) (tcl_tshift hP (Nat.zero_le _))⟩

/-! ## Commutation laws -/

/-- Case analysis for the `TVar` cases: unfold `tshift`/`tsubst` on variables, split every `if`,
and close the arithmetic. -/
local macro "tvar_cases" : tactic =>
  `(tactic| (repeat (first | rw [tshift_tvar] | rw [tsubst_tvar] | split) <;>
    first | rfl | (exfalso; omega) | (congr 1; omega) | skip))

theorem tshift_tshift {k j : Nat} (T : Typ) (h : k ≤ j) :
    tshift (j + 1) (tshift k T) = tshift k (tshift j T) := by
  induction T generalizing k j with
  | Top => rfl
  | TVar y => tvar_cases
  | Arr a b iha ihb => simp only [tshift_arr, iha h, ihb h]
  | All a b iha ihb => simp only [tshift_all, iha h, ihb (Nat.succ_le_succ h)]

theorem tsubst_tshift_cancel (T : Typ) (k : Nat) (P : Typ) : tsubst (tshift k T) k P = T := by
  induction T generalizing k P with
  | Top => rfl
  | TVar y => tvar_cases
  | Arr a b iha ihb => simp only [tshift_arr, tsubst_arr, iha, ihb]
  | All a b iha ihb => simp only [tshift_all, tsubst_all, iha, ihb]

/-- Shifting below the substituted variable. -/
theorem tshift_tsubst_le {j k : Nat} (T P : Typ) (h : j ≤ k) :
    tshift j (tsubst T k P) = tsubst (tshift j T) (k + 1) (tshift j P) := by
  induction T generalizing j k P with
  | Top => rfl
  | TVar y => tvar_cases
  | Arr a b iha ihb => simp only [tsubst_arr, tshift_arr, iha _ h, ihb _ h]
  | All a b iha ihb =>
    simp only [tsubst_all, tshift_all, iha _ h, ihb _ (Nat.succ_le_succ h),
      tshift_tshift P (Nat.zero_le j)]

/-- Shifting above the substituted variable. -/
theorem tshift_tsubst_ge {j k : Nat} (T P : Typ) (h : k ≤ j) :
    tshift j (tsubst T k P) = tsubst (tshift (j + 1) T) k (tshift j P) := by
  induction T generalizing j k P with
  | Top => rfl
  | TVar y => tvar_cases
  | Arr a b iha ihb => simp only [tsubst_arr, tshift_arr, iha _ h, ihb _ h]
  | All a b iha ihb =>
    simp only [tsubst_all, tshift_all, iha _ h, ihb _ (Nat.succ_le_succ h),
      tshift_tshift P (Nat.zero_le j)]

theorem tsubst_tsubst {j k : Nat} (T Q P : Typ) (h : j ≤ k) :
    tsubst (tsubst T j Q) k P = tsubst (tsubst T (k + 1) (tshift j P)) j (tsubst Q k P) := by
  induction T generalizing j k Q P with
  | Top => rfl
  | TVar y =>
    by_cases h1 : y < j
    · have h2 : y < k + 1 := by omega
      have h3 : y < k := by omega
      simp only [tsubst_tvar, h1, h2, h3, ite_true]
    · by_cases h4 : y = j
      · subst h4
        have h2 : y < k + 1 := by omega
        simp only [tsubst_tvar, h1, h2, ite_true, ite_false]
      · rw [tsubst_tvar y j, ite_eq_right h1, ite_eq_right h4]
        by_cases h5 : y < k + 1
        · have h6 : y - 1 < k := by omega
          simp only [tsubst_tvar, h5, h6, h1, h4, ite_true, ite_false]
        · by_cases h7 : y = k + 1
          · subst h7
            simp only [tsubst_tvar, h5, ite_false, Nat.add_sub_cancel, Nat.lt_irrefl, ite_true,
              tsubst_tshift_cancel]
          · have h6 : ¬ y - 1 < k := by omega
            have h8 : ¬ y - 1 = k := by omega
            have h9 : ¬ y - 1 < j := by omega
            have h10 : ¬ y - 1 = j := by omega
            simp only [tsubst_tvar, h5, h6, h7, h8, h9, h10, ite_false]
  | Arr a b iha ihb => simp only [tsubst_arr, iha _ _ h, ihb _ _ h]
  | All a b iha ihb =>
    simp only [tsubst_all, iha _ _ h, ihb _ _ (Nat.succ_le_succ h),
      tshift_tshift P (Nat.zero_le j), tshift_tsubst_le Q P (Nat.zero_le k)]

end SystemF.Lib
