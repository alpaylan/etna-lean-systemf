import EtnaLean.SystemF.Claims.subst_abs_no_incr.Pred
import EtnaLean.SystemF.Claims.subst_abs_no_incr.Bridge
import EtnaLean.SystemF.Lib.Shift
/-!
# SystemF/subst_abs_no_incr: facts about the (base = buggy) checker and the buggy step

The checker of `Sb_subst_abs_no_incr` is the base checker (`Bridge`), so these lemmas are stated
over `SystemF.Impl`'s `getTyp` / `promoteTVar` / `subCheck`, with the library's fuel-free relations
(`Lib/Rel.lean`, `Lib/Shift.lean`) used for determinism and weakening:

* inversion and strictness of `getTyp` (one ill-typed subterm makes the term ill-typed);
* fuel monotonicity of `subCheck`;
* `promoteTVar` / `subCheck` depend on the environment only through `getBound`, `nb`, `wfEnv`
  (`EnvEq`), so removing a term binding does not change them on a well-formed environment;
* determinism of `Typed` and `Promote`;
* iterated `tshift 0` (`tshN`) and closed types;
* the buggy `pstep` on redex-free terms, and `fm t` (the term after one step, or `t`).
-/

namespace SystemF.Claims.subst_abs_no_incr.Basic
open SystemF Typ Term Env SystemF.Impl SystemF.Lib SystemF.Claims.subst_abs_no_incr
open SystemF.Sb_subst_abs_no_incr renaming pstep → sbPstep, subst → sbSubst,
  fromMaybe → sbFromMaybe

/-! ## `getTyp`: inversion and strictness -/

theorem getTyp_var_inv {n : Nat} {e : Env} {x : Nat} {X : Typ}
    (h : Impl.getTyp n e (Var x) = some X) : wfEnv e = true ∧ Impl.getVar e x = some X := by
  simp only [Impl.getTyp] at h
  split at h
  · exact ⟨‹_›, h⟩
  · simp at h

theorem getTyp_abs_inv {n : Nat} {e : Env} {U : Typ} {t : Term} {X : Typ}
    (h : Impl.getTyp n e (Abs U t) = some X) :
    ∃ X', Impl.getTyp n (EVar e U) t = some X' ∧ X = Arr U X' := by
  simp only [Impl.getTyp] at h
  split at h
  · rename_i X' hX'; simp only [Option.some.injEq] at h; exact ⟨X', hX', h.symm⟩
  · simp at h

theorem getTyp_tabs_inv {n : Nat} {e : Env} {U : Typ} {t : Term} {X : Typ}
    (h : Impl.getTyp n e (TAbs U t) = some X) :
    ∃ X', Impl.getTyp n (EBound e U) t = some X' ∧ X = All U X' := by
  simp only [Impl.getTyp] at h
  split at h
  · rename_i X' hX'; simp only [Option.some.injEq] at h; exact ⟨X', hX', h.symm⟩
  · simp at h

theorem getTyp_app_inv {n : Nat} {e : Env} {t1 t2 : Term} {X : Typ}
    (h : Impl.getTyp n e (App t1 t2) = some X) :
    ∃ A d B, Impl.getTyp n e t1 = some A ∧ Impl.promoteTVar n e A = some (Arr d X) ∧
      Impl.getTyp n e t2 = some B ∧ Impl.subCheck n e B d = true := by
  simp only [Impl.getTyp] at h
  split at h
  · simp at h
  · rename_i A hA
    split at h
    · rename_i d c hp
      split at h
      · rename_i B hB
        split at h
        · rename_i hs
          simp only [Option.some.injEq] at h
          subst h
          exact ⟨A, d, B, hA, hp, hB, hs⟩
        · simp at h
      · simp at h
    · simp at h

theorem getTyp_tapp_inv {n : Nat} {e : Env} {t : Term} {T X : Typ}
    (h : Impl.getTyp n e (TApp t T) = some X) :
    ∃ A b c, Impl.getTyp n e t = some A ∧ Impl.promoteTVar n e A = some (All b c) ∧
      Impl.subCheck n e T b = true ∧ X = tsubst c 0 T := by
  simp only [Impl.getTyp] at h
  split at h
  · rename_i A hA
    split at h
    · rename_i b c hp
      split at h
      · rename_i hs
        simp only [Option.some.injEq] at h
        exact ⟨A, b, c, hA, hp, hs, h.symm⟩
      · simp at h
    · simp at h
  · simp at h

theorem getTyp_abs_none {n : Nat} {e : Env} {U : Typ} {t : Term}
    (h : Impl.getTyp n (EVar e U) t = none) : Impl.getTyp n e (Abs U t) = none := by
  simp only [Impl.getTyp, h]

theorem getTyp_tabs_none {n : Nat} {e : Env} {U : Typ} {t : Term}
    (h : Impl.getTyp n (EBound e U) t = none) : Impl.getTyp n e (TAbs U t) = none := by
  simp only [Impl.getTyp, h]

theorem getTyp_app_none_left {n : Nat} {e : Env} {t1 t2 : Term}
    (h : Impl.getTyp n e t1 = none) : Impl.getTyp n e (App t1 t2) = none := by
  simp only [Impl.getTyp, h]

theorem getTyp_app_none_right {n : Nat} {e : Env} {t1 t2 : Term}
    (h : Impl.getTyp n e t2 = none) : Impl.getTyp n e (App t1 t2) = none := by
  cases hX : Impl.getTyp n e (App t1 t2) with
  | none => rfl
  | some X =>
    obtain ⟨_, _, _, _, _, hB, _⟩ := getTyp_app_inv hX
    rw [h] at hB; cases hB

theorem getTyp_tapp_none {n : Nat} {e : Env} {t : Term} {T : Typ}
    (h : Impl.getTyp n e t = none) : Impl.getTyp n e (TApp t T) = none := by
  simp only [Impl.getTyp, h]

/-- The redex `App (Abs b body) a` has the type of `body` (when it has one). -/
theorem getTyp_redex {n : Nat} {e : Env} {b : Typ} {body a : Term} {X : Typ}
    (h : Impl.getTyp n e (App (Abs b body) a) = some X) :
    Impl.getTyp n (EVar e b) body = some X := by
  obtain ⟨A, d, B, hA, hp, -, -⟩ := getTyp_app_inv h
  obtain ⟨X', hX', rfl⟩ := getTyp_abs_inv hA
  cases n with
  | zero => simp [Impl.promoteTVar] at hp
  | succ n =>
    simp only [Impl.promoteTVar] at hp
    split at hp
    · simp at hp
    · simp only [Option.some.injEq, Arr.injEq] at hp
      rw [hp.2] at hX'; exact hX'

theorem promoteTVar_wf {n : Nat} {e : Env} {S X : Typ} (h : Impl.promoteTVar n e S = some X) :
    wfEnv e = true := (promote_of_promoteTVar h).wf.1

/-! ## Fuel monotonicity of `subCheck` -/

theorem subCheck_mono : ∀ (n m : Nat) (e : Env) (S T : Typ),
    Impl.subCheck n e S T = true → n ≤ m → Impl.subCheck m e S T = true := by
  intro n
  induction n with
  | zero => intro m e S T h; simp [Impl.subCheck] at h
  | succ n ih =>
    intro m e S T h hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have ih' : ∀ e S T, Impl.subCheck n e S T = true → Impl.subCheck m e S T = true :=
      fun e S T h => ih m e S T h (by omega)
    cases T with
    | Top => simpa only [Impl.subCheck] using h
    | TVar y =>
      cases S with
      | TVar x =>
        simp only [Impl.subCheck] at h ⊢
        split at h
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ‹_›)]; exact h
        · rw [ite_eq_right_of_eq_false _ _ (eq_false ‹_›)]
          split at h
          · exact ih' _ _ _ h
          · simp at h
      | _ => simp [Impl.subCheck] at h
    | Arr T1 T2 =>
      cases S with
      | TVar x =>
        simp only [Impl.subCheck] at h ⊢
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp))] at h ⊢
        split at h
        · exact ih' _ _ _ h
        · simp at h
      | Arr S1 S2 =>
        simp only [Impl.subCheck, Bool.and_eq_true] at h ⊢
        exact ⟨ih' _ _ _ h.1, ih' _ _ _ h.2⟩
      | _ => simp [Impl.subCheck] at h
    | All T1 T2 =>
      cases S with
      | TVar x =>
        simp only [Impl.subCheck] at h ⊢
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp))] at h ⊢
        split at h
        · exact ih' _ _ _ h
        · simp at h
      | All S1 S2 =>
        simp only [Impl.subCheck, Bool.and_eq_true] at h ⊢
        exact ⟨ih' _ _ _ h.1, ih' _ _ _ h.2⟩
      | _ => simp [Impl.subCheck] at h

/-- A `subCheck` false at fuel `1000` is false at every smaller fuel. -/
theorem subCheck_false_le {n : Nat} {e : Env} {S T : Typ} (hn : n ≤ 1000)
    (h : Impl.subCheck 1000 e S T = false) : Impl.subCheck n e S T = false := by
  cases hs : Impl.subCheck n e S T with
  | false => rfl
  | true => rw [subCheck_mono n 1000 e S T hs hn] at h; cases h

/-- Descent through equal `Arr` heads. -/
theorem subCheck_arr_false {n : Nat} {e : Env} {U R T : Typ}
    (h : ∀ k, k + 1 = n → Impl.subCheck k e R T = false) :
    Impl.subCheck n e (Arr U R) (Arr U T) = false := by
  cases n with
  | zero => rfl
  | succ k => simp only [Impl.subCheck, h k rfl, Bool.and_false]

/-- Descent through equal `All` heads (the bound joins the type-binder environment). -/
theorem subCheck_all_false {n : Nat} {e : Env} {U R T : Typ}
    (h : ∀ k, k + 1 = n → Impl.subCheck k (EBound e U) R T = false) :
    Impl.subCheck n e (All U R) (All U T) = false := by
  cases n with
  | zero => rfl
  | succ k => simp only [Impl.subCheck, h k rfl, Bool.and_false]

/-! ## Environments that agree on bounds and well-formedness -/

/-- `e` and `E` have the same bounds, the same number of type bindings, and both are well formed. -/
structure EnvEq (e E : Env) : Prop where
  bound : ∀ x, Impl.getBound e x = Impl.getBound E x
  nbEq : nb e = nb E
  wf : wfEnv e = true
  wf' : wfEnv E = true

theorem EnvEq.wfTyp_eq {e E : Env} (h : EnvEq e E) (T : Typ) : wfTyp e T = wfTyp E T := by
  rw [Lib.wfTyp_eq, Lib.wfTyp_eq, h.nbEq]

theorem EnvEq.ebound {e E : Env} (h : EnvEq e E) (U : Typ) (hU : wfTyp e U = true) :
    EnvEq (EBound e U) (EBound E U) where
  bound x := by
    cases x with
    | zero => rfl
    | succ x => simp only [getBound_ebound_succ, h.bound x]
  nbEq := by simp only [Lib.nb, h.nbEq]
  wf := by simp only [wfEnv_ebound, hU, h.wf, Bool.and_self]
  wf' := by simp only [wfEnv_ebound, ← h.wfTyp_eq, hU, h.wf', Bool.and_self]

theorem promoteTVar_envEq : ∀ (n : Nat) {e E : Env}, EnvEq e E → ∀ S,
    Impl.promoteTVar n e S = Impl.promoteTVar n E S := by
  intro n
  induction n with
  | zero => intro e E _ S; rfl
  | succ n ih =>
    intro e E h S
    cases S <;> simp only [Impl.promoteTVar, h.bound, ih h, h.wf, h.wf', h.wfTyp_eq]

theorem subCheck_envEq : ∀ (n : Nat) {e E : Env}, EnvEq e E → ∀ S T,
    Impl.subCheck n e S T = Impl.subCheck n E S T := by
  intro n
  induction n with
  | zero => intro e E _ S T; rfl
  | succ n ih =>
    intro e E h S T
    cases T with
    | Top => simp only [Impl.subCheck, h.wf, h.wf', h.wfTyp_eq]
    | TVar y =>
      cases S <;> simp only [Impl.subCheck, h.wf, h.wf', h.wfTyp_eq, h.bound, ih h]
    | Arr T1 T2 =>
      cases S <;> simp only [Impl.subCheck, h.wf, h.wf', h.wfTyp_eq, h.bound, ih h]
    | All T1 T2 =>
      cases S with
      | All S1 S2 =>
        simp only [Impl.subCheck]
        by_cases hT1 : wfTyp e T1 = true
        · rw [ih h, ih (h.ebound T1 hT1)]
        · -- an ill-formed bound fails both sides: neither `subCheck n e T1 S1` holds
          have hf : ∀ (e' : Env), wfTyp e' T1 = false → Impl.subCheck n e' T1 S1 = false := by
            intro e' he'
            cases hs : Impl.subCheck n e' T1 S1 with
            | false => rfl
            | true => rw [(sub_of_subCheck hs).wf.2.1] at he'; cases he'
          have h1 : wfTyp e T1 = false := by simpa using hT1
          have h2 : wfTyp E T1 = false := by rw [← h.wfTyp_eq]; exact h1
          rw [hf e h1, hf E h2, Bool.false_and, Bool.false_and]
      | _ => simp only [Impl.subCheck, h.wf, h.wf', h.wfTyp_eq, h.bound, ih h]

/-- Removing a term binding: `e` is `E` with a term binding inserted, and `e` is well formed. -/
theorem envEq_of_insV {k : Nat} {E e : Env} (hi : InsV k E e) (he : wfEnv e = true) : EnvEq e E where
  bound x := hi.getBound x
  nbEq := hi.nb_eq
  wf := he
  wf' := hi.wfEnv_iff.1 he

/-! ## Determinism of the relations -/

theorem typed_det {e : Env} {t : Term} {A B : Typ} (hA : Typed e t A) (hB : Typed e t B) : A = B := by
  obtain ⟨N1, h1⟩ := getTyp_of_typed hA
  obtain ⟨N2, h2⟩ := getTyp_of_typed hB
  have := (h1 (max N1 N2) (by omega)).symm.trans (h2 (max N1 N2) (by omega))
  simpa using this

theorem promote_det {e : Env} {S A B : Typ} (hA : Promote e S A) (hB : Promote e S B) : A = B := by
  obtain ⟨N1, h1⟩ := promoteTVar_of_promote hA
  obtain ⟨N2, h2⟩ := promoteTVar_of_promote hB
  have := (h1 (max N1 N2) (by omega)).symm.trans (h2 (max N1 N2) (by omega))
  simpa using this

/-! ## Iterated `tshift 0`, and closed types -/

/-- `tshift 0` applied `m` times. -/
def tshN : Nat → Typ → Typ
  | 0, A => A
  | m + 1, A => tshift 0 (tshN m A)

theorem tshift_closed : ∀ (T : Typ) (n k : Nat), typClosedBelow n T = true → n ≤ k →
    tshift k T = T := by
  intro T
  induction T with
  | Top => intros; rfl
  | TVar y =>
    intro n k h hk
    simp only [typClosedBelow, decide_eq_true_eq] at h
    rw [tshift_tvar, ite_eq_right_iff.2 (fun h' => absurd h' (by omega))]
  | Arr a b iha ihb =>
    intro n k h hk
    simp only [typClosedBelow, Bool.and_eq_true] at h
    rw [tshift_arr, iha n k h.1 hk, ihb n k h.2 hk]
  | All a b iha ihb =>
    intro n k h hk
    simp only [typClosedBelow, Bool.and_eq_true] at h
    rw [tshift_all, iha n k h.1 hk, ihb (n + 1) (k + 1) h.2 (by omega)]

theorem tsubst_closed : ∀ (T : Typ) (n k : Nat) (P : Typ), typClosedBelow n T = true → n ≤ k →
    tsubst T k P = T := by
  intro T
  induction T with
  | Top => intros; rfl
  | TVar y =>
    intro n k P h hk
    simp only [typClosedBelow, decide_eq_true_eq] at h
    rw [tsubst_tvar]; simp only [show y < k from by omega, ite_true]
  | Arr a b iha ihb =>
    intro n k P h hk
    simp only [typClosedBelow, Bool.and_eq_true] at h
    rw [tsubst_arr, iha n k P h.1 hk, ihb n k P h.2 hk]
  | All a b iha ihb =>
    intro n k P h hk
    simp only [typClosedBelow, Bool.and_eq_true] at h
    rw [tsubst_all, iha n k P h.1 hk, ihb (n + 1) (k + 1) _ h.2 (by omega)]

theorem tshN_closed {T : Typ} (h : typClosedBelow 0 T = true) : ∀ m, tshN m T = T
  | 0 => rfl
  | m + 1 => by simp only [tshN, tshN_closed h m, tshift_closed T 0 0 h (Nat.le_refl 0)]

/-- A shifted type with an `Arr` head was an `Arr`, with the codomain shifted. -/
theorem tshN_eq_arr : ∀ (m : Nat) {H d c : Typ}, tshN m H = Arr d c →
    ∃ d0 c0, H = Arr d0 c0 ∧ c = tshN m c0
  | 0, H, d, c, h => ⟨d, c, h, rfl⟩
  | m + 1, H, d, c, h => by
    simp only [tshN] at h
    cases hx : tshN m H with
    | Top => rw [hx] at h; cases h
    | TVar y => rw [hx, tshift_tvar] at h; split at h <;> cases h
    | All a b => rw [hx, tshift_all] at h; cases h
    | Arr a b =>
      rw [hx, tshift_arr] at h
      cases h
      obtain ⟨d0, c0, rfl, hb⟩ := tshN_eq_arr m hx
      exact ⟨d0, c0, rfl, by simp only [tshN, hb]⟩

/-- A shifted type with an `All` head was an `All`; a closed body is unchanged. -/
theorem tshN_eq_all : ∀ (m : Nat) {H b c : Typ}, tshN m H = All b c →
    ∃ b0 c0, H = All b0 c0 ∧ (typClosedBelow 0 c0 = true → c = c0)
  | 0, H, b, c, h => ⟨b, c, h, fun _ => rfl⟩
  | m + 1, H, b, c, h => by
    simp only [tshN] at h
    cases hx : tshN m H with
    | Top => rw [hx] at h; cases h
    | TVar y => rw [hx, tshift_tvar] at h; split at h <;> cases h
    | Arr a b => rw [hx, tshift_arr] at h; cases h
    | All a b' =>
      rw [hx, tshift_all] at h
      cases h
      obtain ⟨b0, c0, rfl, hc⟩ := tshN_eq_all m hx
      refine ⟨b0, c0, rfl, fun hcl => ?_⟩
      rw [hc hcl, tshift_closed c0 0 1 hcl (Nat.zero_le 1)]

/-! ## The buggy step -/

/-- The term after one step of the buggy `pstep`, or the term itself. -/
def fm (t : Term) : Term := sbFromMaybe t (sbPstep t)

theorem redexFree_app {t1 : Term} (h1 : ∀ U b, t1 ≠ Abs U b) (t2 : Term) :
    redexFree (App t1 t2) = (redexFree t1 && redexFree t2) := by
  cases t1 with
  | Abs U b => exact absurd rfl (h1 U b)
  | _ => rfl

theorem redexFree_tapp {t : Term} (h : ∀ U b, t ≠ TAbs U b) (T : Typ) :
    redexFree (TApp t T) = redexFree t := by
  cases t with
  | TAbs U b => exact absurd rfl (h U b)
  | _ => rfl

theorem pstep_app_eq {t1 : Term} (h1 : ∀ U b, t1 ≠ Abs U b) (t2 : Term) :
    sbPstep (App t1 t2) = match sbPstep t1, sbPstep t2 with
      | none, none => none
      | mt1, mt2 => some (App (sbFromMaybe t1 mt1) (sbFromMaybe t2 mt2)) :=
  SystemF.Sb_subst_abs_no_incr.pstep.eq_3 _ _ (fun U b h => h1 U b h)

theorem pstep_tapp_eq {t : Term} (h : ∀ U b, t ≠ TAbs U b) (T : Typ) :
    sbPstep (TApp t T) = (sbPstep t).bind (fun t' => some (TApp t' T)) :=
  SystemF.Sb_subst_abs_no_incr.pstep.eq_6 _ _ (fun U b h' => h U b h')

theorem pstep_none_of_redexFree : ∀ (t : Term), redexFree t = true → sbPstep t = none := by
  intro t
  induction t with
  | Var _ => intro _; rfl
  | Abs U t ih => intro h; simp only [redexFree] at h; simp [sbPstep, ih h]
  | TAbs U t ih => intro h; simp only [redexFree] at h; simp [sbPstep, ih h]
  | App t1 t2 ih1 ih2 =>
    intro h
    by_cases hA : ∃ U b, t1 = Abs U b
    · obtain ⟨U, b, rfl⟩ := hA; simp [redexFree] at h
    · have h1 : ∀ U b, t1 ≠ Abs U b := fun U b he => hA ⟨U, b, he⟩
      rw [redexFree_app h1, Bool.and_eq_true] at h
      rw [pstep_app_eq h1, ih1 h.1, ih2 h.2]
  | TApp t T ih =>
    intro h
    by_cases hA : ∃ U b, t = TAbs U b
    · obtain ⟨U, b, rfl⟩ := hA; simp [redexFree] at h
    · have h1 : ∀ U b, t ≠ TAbs U b := fun U b he => hA ⟨U, b, he⟩
      rw [redexFree_tapp h1] at h
      rw [pstep_tapp_eq h1, ih h]; rfl

theorem redexFree_of_pstep_none : ∀ (t : Term), sbPstep t = none → redexFree t = true := by
  intro t
  induction t with
  | Var _ => intro _; rfl
  | Abs U t ih =>
    intro h
    simp only [redexFree]
    cases hp : sbPstep t with
    | none => exact ih hp
    | some _ => simp [sbPstep, hp] at h
  | TAbs U t ih =>
    intro h
    simp only [redexFree]
    cases hp : sbPstep t with
    | none => exact ih hp
    | some _ => simp [sbPstep, hp] at h
  | App t1 t2 ih1 ih2 =>
    intro h
    by_cases hA : ∃ U b, t1 = Abs U b
    · obtain ⟨U, b, rfl⟩ := hA; simp [sbPstep] at h
    · have h1 : ∀ U b, t1 ≠ Abs U b := fun U b he => hA ⟨U, b, he⟩
      rw [pstep_app_eq h1] at h
      rw [redexFree_app h1, Bool.and_eq_true]
      cases hp1 : sbPstep t1 <;> cases hp2 : sbPstep t2 <;> simp only [hp1, hp2] at h
      · exact ⟨ih1 hp1, ih2 hp2⟩
      all_goals cases h
  | TApp t T ih =>
    intro h
    by_cases hA : ∃ U b, t = TAbs U b
    · obtain ⟨U, b, rfl⟩ := hA; simp [sbPstep] at h
    · have h1 : ∀ U b, t ≠ TAbs U b := fun U b he => hA ⟨U, b, he⟩
      rw [pstep_tapp_eq h1] at h
      rw [redexFree_tapp h1]
      cases hp : sbPstep t with
      | none => exact ih hp
      | some _ => rw [hp] at h; cases h

theorem fm_of_redexFree {t : Term} (h : redexFree t = true) : fm t = t := by
  simp only [fm, pstep_none_of_redexFree t h, sbFromMaybe]

theorem pstep_of_not_redexFree {t : Term} (h : redexFree t = false) : sbPstep t = some (fm t) := by
  cases hp : sbPstep t with
  | none => rw [redexFree_of_pstep_none t hp] at h; cases h
  | some t' => simp only [fm, hp, sbFromMaybe]

theorem fm_var (x : Nat) : fm (Var x) = Var x := rfl

theorem fm_abs (U : Typ) (t : Term) : fm (Abs U t) = Abs U (fm t) := by
  cases hp : sbPstep t <;> simp [fm, sbPstep, hp, sbFromMaybe]

theorem fm_tabs (U : Typ) (t : Term) : fm (TAbs U t) = TAbs U (fm t) := by
  cases hp : sbPstep t <;> simp [fm, sbPstep, hp, sbFromMaybe]

theorem fm_redex (U : Typ) (b a : Term) : fm (App (Abs U b) a) = sbSubst (fm b) 0 (fm a) := by
  simp [fm, sbPstep, sbFromMaybe]

theorem fm_app {t1 : Term} (h1 : ∀ U b, t1 ≠ Abs U b) (t2 : Term) :
    fm (App t1 t2) = App (fm t1) (fm t2) := by
  unfold fm
  rw [pstep_app_eq h1]
  cases sbPstep t1 <;> cases sbPstep t2 <;> rfl

theorem fm_tapp {t : Term} (h : ∀ U b, t ≠ TAbs U b) (T : Typ) :
    fm (TApp t T) = TApp (fm t) T := by
  unfold fm
  rw [pstep_tapp_eq h]
  cases sbPstep t <;> rfl

/-! ## The buggy substitution -/

theorem sbSubst_abs (U : Typ) (t : Term) (x : Nat) (s : Term) :
    sbSubst (Abs U t) x s = Abs U (sbSubst t x (Impl.shift 0 s)) := by
  simp only [sbSubst, Bridge.shift_eq]

theorem sbSubst_tabs (U : Typ) (t : Term) (x : Nat) (s : Term) :
    sbSubst (TAbs U t) x s = TAbs U (sbSubst t x (Impl.shiftTyp 0 s)) := by
  simp only [sbSubst, Bridge.shiftTyp_eq]

theorem sbSubst_app (t1 t2 : Term) (x : Nat) (s : Term) :
    sbSubst (App t1 t2) x s = App (sbSubst t1 x s) (sbSubst t2 x s) := rfl

theorem sbSubst_tapp (t : Term) (T : Typ) (x : Nat) (s : Term) :
    sbSubst (TApp t T) x s = TApp (sbSubst t x s) T := rfl

theorem sbSubst_var_zero (s : Term) : sbSubst (Var 0) 0 s = s := rfl

theorem sbSubst_var_succ (h : Nat) (s : Term) : sbSubst (Var (h + 1)) 0 s = Var h := by
  simp [sbSubst]

end SystemF.Claims.subst_abs_no_incr.Basic
