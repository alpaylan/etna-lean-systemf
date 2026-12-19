import EtnaLean.SystemF.Claims.subst_var_flip.Pred
/-!
# SystemF/subst_var_flip: bug soundness (BS)

`member x` ⇒ the buggy reduct `pstep x.t` has an unbound term variable, so the buggy checker
rejects it (`getTyp` is `none` on any term with a free term variable in `.Empty`), while the
input is typed (`Valid`); hence `prop_SinglePreserve x.t = some false`.

The invariant (`outruns_hasFree`): if `outruns m p r t`, then the parallel reduct `ps t` (the
reduct of `pstep`, or `t` itself when `pstep t = none`) has a free variable of index `≥ p`, and of
index `≥ p + 1` when `r` (the outermost λ of the path is a redex λ). The buggy `subst u x s`
leaves every `Var y` with `y > x` (relative to the binders of `u`) untouched, so a free variable
of index `≥ 1` survives every contraction (`hasFree_subst_low`); `shift` only raises indices and
`substTyp`/`shiftTyp` do not touch term variables, so a free variable of an argument survives
being substituted at a direct occurrence of the parameter (`hasFree_subst_occ`). Only the
definitions of the buggy code are used (no `Lib` theorem).
-/

namespace SystemF.Claims.subst_var_flip
open SystemF Typ Term Env SystemF.Sb_subst_var_flip

namespace BS

/-! ## Free term variables -/

/-- `u` has an occurrence `Var y` under `d` λs of `u` with `k + d ≤ y`: a free term variable of
index at least `k`. -/
def hasFree (k : Nat) : Term → Bool
  | Var y => decide (k ≤ y)
  | Abs _ b => hasFree (k + 1) b
  | App f a => hasFree k f || hasFree k a
  | TAbs _ b => hasFree k b
  | TApp f _ => hasFree k f

theorem hasFree_mono : ∀ (u : Term) (k k' : Nat), hasFree k u = true → k' ≤ k → hasFree k' u = true
  | Var y, k, k', h, hk => by simp [hasFree] at *; omega
  | Abs _ b, k, k', h, hk => hasFree_mono b (k + 1) (k' + 1) h (by omega)
  | App f a, k, k', h, hk => by
    simp only [hasFree, Bool.or_eq_true] at *
    exact h.imp (hasFree_mono f k k' · hk) (hasFree_mono a k k' · hk)
  | TAbs _ b, k, k', h, hk => hasFree_mono b k k' h hk
  | TApp f _, k, k', h, hk => hasFree_mono f k k' h hk

/-- The number of term variables of an environment. -/
def nv : Env → Nat
  | .Empty => 0
  | EVar e _ => nv e + 1
  | EBound e _ => nv e

theorem getVar_none : ∀ (e : Env) (x : Nat), nv e ≤ x → getVar e x = none
  | .Empty, _, _ => rfl
  | EVar e _, x, h => by
    obtain ⟨x, rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by simp [nv] at h; omega⟩
    simp only [getVar, Nat.add_sub_cancel]
    exact getVar_none e x (by simp [nv] at h; omega)
  | EBound e _, x, h => by
    simp only [getVar, getVar_none e x (by simpa [nv] using h)]

/-- A term with a free term variable of index `≥ nv e` has no type in `e`, at any fuel. -/
theorem getTyp_none_of_hasFree (n : Nat) :
    ∀ (t : Term) (e : Env) (k : Nat), hasFree k t = true → nv e ≤ k → getTyp n e t = none
  | Var y, e, k, h, hk => by
    simp only [hasFree, decide_eq_true_eq] at h
    simp only [getTyp, getVar_none e y (by omega), ite_self]
  | Abs T b, e, k, h, hk => by
    simp only [getTyp, getTyp_none_of_hasFree n b (EVar e T) (k + 1) h (by simp [nv]; omega)]
  | App f a, e, k, h, hk => by
    simp only [hasFree, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [getTyp, getTyp_none_of_hasFree n f e k h hk]
    · simp only [getTyp, getTyp_none_of_hasFree n a e k h hk]
      repeat' split
      all_goals simp_all
  | TAbs T b, e, k, h, hk => by
    simp only [getTyp, getTyp_none_of_hasFree n b (EBound e T) k h (by simpa [nv] using hk)]
  | TApp f T, e, k, h, hk => by
    simp only [getTyp, getTyp_none_of_hasFree n f e k h hk]

/-! ## Shifting and substitution keep free variables -/

theorem hasFree_shift :
    ∀ (u : Term) (c k : Nat), hasFree k u = true → c ≤ k → hasFree (k + 1) (shift (c : Int) u) = true
  | Var y, c, k, h, hc => by
    simp only [hasFree, decide_eq_true_eq] at h
    simp only [shift, Int.toNat_natCast]
    split <;> simp [hasFree] <;> omega
  | Abs T b, c, k, h, hc => by
    simp only [shift, Int.toNat_natCast, hasFree]
    exact hasFree_shift b (1 + c) (k + 1) h (by omega)
  | App f a, c, k, h, hc => by
    simp only [hasFree, Bool.or_eq_true, shift] at *
    exact h.imp (hasFree_shift f c k · hc) (hasFree_shift a c k · hc)
  | TAbs T b, c, k, h, hc => hasFree_shift b c k h hc
  | TApp f T, c, k, h, hc => hasFree_shift f c k h hc

theorem hasFree_shiftTyp : ∀ (u : Term) (c k : Nat), hasFree k u = true → hasFree k (shiftTyp c u) = true
  | Var y, c, k, h => h
  | Abs T b, c, k, h => hasFree_shiftTyp b c (k + 1) h
  | App f a, c, k, h => by
    simp only [hasFree, Bool.or_eq_true, shiftTyp] at *
    exact h.imp (hasFree_shiftTyp f c k) (hasFree_shiftTyp a c k)
  | TAbs T b, c, k, h => hasFree_shiftTyp b (1 + c) k h
  | TApp f T, c, k, h => hasFree_shiftTyp f c k h

theorem hasFree_substTyp :
    ∀ (u : Term) (c : Nat) (U : Typ) (k : Nat), hasFree k u = true → hasFree k (substTyp u c U) = true
  | Var y, c, U, k, h => h
  | Abs T b, c, U, k, h => hasFree_substTyp b c U (k + 1) h
  | App f a, c, U, k, h => by
    simp only [hasFree, Bool.or_eq_true, substTyp] at *
    exact h.imp (hasFree_substTyp f c U k) (hasFree_substTyp a c U k)
  | TAbs T b, c, U, k, h => hasFree_substTyp b (1 + c) (tshift 0 U) k h
  | TApp f T, c, U, k, h => hasFree_substTyp f c U k h

/-- The buggy `subst u x s` leaves `Var y` with `y > x` untouched: a free variable of index
`k > x` survives. -/
theorem hasFree_subst_low :
    ∀ (u : Term) (x k : Nat) (s : Term), hasFree k u = true → x < k → hasFree k (subst u x s) = true
  | Var y, x, k, s, h, hx => by
    simp only [hasFree, decide_eq_true_eq] at h
    have h1 : ¬ y < x := by omega
    have h2 : ¬ y = x := by omega
    simp only [subst, h1, h2, ite_false, hasFree, decide_eq_true_eq]
    exact h
  | Abs T b, x, k, s, h, hx => hasFree_subst_low b (1 + x) (k + 1) (shift 0 s) h (by omega)
  | App f a, x, k, s, h, hx => by
    simp only [hasFree, Bool.or_eq_true, subst] at *
    exact h.imp (hasFree_subst_low f x k s · hx) (hasFree_subst_low a x k s · hx)
  | TAbs T b, x, k, s, h, hx => hasFree_subst_low b x k (shiftTyp 0 s) h hx
  | TApp f T, x, k, s, h, hx => hasFree_subst_low f x k s h hx

/-- `u` has an occurrence of the variable bound `x` λs out (relative to `u`'s root), reached
through `Abs`/`TAbs` bodies, either side of an application and the function of a type
application: `usesParam` on a term without redexes on the path. -/
def occ (i : Nat) : Term → Bool
  | Var y => y == i
  | Abs _ b => occ (i + 1) b
  | App f a => occ i f || occ i a
  | TAbs _ b => occ i b
  | TApp f _ => occ i f

/-- Substituting `s` at a direct occurrence of the substituted variable keeps `s`'s free
variables free (`shift` only raises indices). -/
theorem hasFree_subst_occ :
    ∀ (u : Term) (x k : Nat) (s : Term), occ x u = true → hasFree k s = true →
      hasFree k (subst u x s) = true
  | Var y, x, k, s, h, hs => by
    simp only [occ, beq_iff_eq] at h
    subst h
    simp only [subst, Nat.lt_irrefl, ite_false, ite_true]
    exact hs
  | Abs T b, x, k, s, h, hs => by
    simp only [occ] at h
    simp only [subst, hasFree]
    exact hasFree_subst_occ b (1 + x) (k + 1) (shift 0 s) (by rwa [Nat.add_comm])
      (hasFree_shift s 0 k hs (Nat.zero_le _))
  | App f a, x, k, s, h, hs => by
    simp only [occ, hasFree, Bool.or_eq_true, subst] at *
    exact h.imp (hasFree_subst_occ f x k s · hs) (hasFree_subst_occ a x k s · hs)
  | TAbs T b, x, k, s, h, hs =>
    hasFree_subst_occ b x k (shiftTyp 0 s) h (hasFree_shiftTyp s 0 k hs)
  | TApp f T, x, k, s, h, hs => hasFree_subst_occ f x k s h hs

theorem occ_substTyp :
    ∀ (u : Term) (c : Nat) (U : Typ) (i : Nat), occ i u = true → occ i (substTyp u c U) = true
  | Var y, c, U, i, h => h
  | Abs T b, c, U, i, h => occ_substTyp b c U (i + 1) h
  | App f a, c, U, i, h => by
    simp only [occ, Bool.or_eq_true, substTyp] at *
    exact h.imp (occ_substTyp f c U i) (occ_substTyp a c U i)
  | TAbs T b, c, U, i, h => occ_substTyp b (1 + c) (tshift 0 U) i h
  | TApp f T, c, U, i, h => occ_substTyp f c U i h

/-! ## The parallel reduct -/

/-- The reduct of `pstep`, or `t` itself when nothing reduces. -/
def ps (t : Term) : Term := fromMaybe t (pstep t)

theorem ps_var (y : Nat) : ps (Var y) = Var y := rfl

theorem ps_abs (T : Typ) (b : Term) : ps (Abs T b) = Abs T (ps b) := by
  cases h : pstep b <;> simp [ps, pstep, h, fromMaybe]

theorem ps_redex (T : Typ) (b a : Term) : ps (App (Abs T b) a) = subst (ps b) 0 (ps a) := rfl

theorem ps_app {f : Term} (hf : ∀ T b, f ≠ Abs T b) (a : Term) :
    ps (App f a) = App (ps f) (ps a) := by
  unfold ps
  rw [pstep.eq_3 f a (fun T b h => hf T b h)]
  cases pstep f <;> cases pstep a <;> rfl

theorem ps_tabs (T : Typ) (b : Term) : ps (TAbs T b) = TAbs T (ps b) := by
  cases h : pstep b <;> simp [ps, pstep, h, fromMaybe]

theorem ps_tredex (T : Typ) (b : Term) (U : Typ) : ps (TApp (TAbs T b) U) = substTyp (ps b) 0 U := rfl

theorem ps_tapp {f : Term} (hf : ∀ T b, f ≠ TAbs T b) (U : Typ) : ps (TApp f U) = TApp (ps f) U := by
  unfold ps
  rw [pstep.eq_6 f U (fun T b h => hf T b h)]
  cases pstep f <;> rfl

/-- A direct use of the parameter survives the step (the path crosses no β-redex, and a type
β-redex only rewrites types). -/
theorem usesParam_occ : ∀ (i : Nat) (b : Term), usesParam i b = true → occ i (ps b) = true
  | i, Var y, h => by simpa [usesParam, occ, ps_var] using h
  | i, Abs T b, h => by
    rw [ps_abs]
    exact usesParam_occ (i + 1) b h
  | i, App (Abs T b) a, h => by simp [usesParam] at h
  | i, App (Var y) a, h | i, App (App f1 f2) a, h | i, App (TAbs T f1) a, h
  | i, App (TApp f1 T) a, h => by
    rw [ps_app (by simp)]
    simp only [usesParam, occ, Bool.or_eq_true] at *
    exact h.imp (usesParam_occ i _) (usesParam_occ i a)
  | i, TAbs T b, h => by
    rw [ps_tabs]
    exact usesParam_occ i b h
  | i, TApp (TAbs T b) U, h => by
    rw [ps_tredex]
    exact occ_substTyp _ 0 U i (by simpa [occ, ps_tabs] using usesParam_occ i (TAbs T b) h)
  | i, TApp (Var y) U, h | i, TApp (Abs T f1) U, h | i, TApp (App f1 f2) U, h
  | i, TApp (TApp f1 T) U, h => by
    rw [ps_tapp (by simp)]
    exact usesParam_occ i _ h

/-! ## The invariant -/

theorem outruns_app {f : Term} (hf : ∀ T b, f ≠ Abs T b) (m p : Nat) (r : Bool) (a : Term) :
    outruns m p r (App f a) = (outruns m p r f || outruns m p r a) := by
  cases f with
  | Abs T b => exact absurd rfl (hf T b)
  | _ => rfl

/-- `outruns m p r t` ⇒ the reduct of `t` has a free variable of index `≥ p`, and `≥ p + 1`
when `r`. The side condition (`m = 0`, or a plain λ above, or the outermost λ is a redex λ)
holds at the root and is kept by every recursive call of `outruns`. -/
theorem outruns_hasFree :
    ∀ (m p : Nat) (r : Bool) (t : Term), outruns m p r t = true → (m = 0 ∨ 0 < p ∨ r = true) →
      hasFree p (ps t) = true ∧ (r = true → hasFree (p + 1) (ps t) = true)
  | m, p, r, Var y, h, _ => by
    simp only [outruns, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨⟨_, hpy⟩, hs⟩ := h
    simp only [ps_var, hasFree, decide_eq_true_eq]
    cases r
    · exact ⟨hpy, by simp⟩
    · simp only [Bool.not_true, Bool.false_eq_true, or_false] at hs
      exact ⟨hpy, fun _ => hs⟩
  | m, p, r, Abs T b, h, _ => by
    rw [ps_abs]
    exact outruns_hasFree (m + 1) (p + 1) r b h (Or.inr (Or.inl (by omega)))
  | m, p, r, App (Abs T b) a, h, hinv => by
    rw [ps_redex]
    simp only [outruns, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with hb | ⟨hu, ha⟩
    · have ih := outruns_hasFree (m + 1) p (r || m == 0) b hb
        (by rcases hinv with h0 | h0 | h0 <;> simp [h0])
      refine ⟨?_, fun hr => hasFree_subst_low _ 0 (p + 1) _ (ih.2 (by simp [hr])) (by omega)⟩
      rcases Nat.eq_zero_or_pos p with hp | hp
      · have hr' : (r || m == 0) = true := by
          subst hp; rcases hinv with hm | hp | hr <;> simp_all
        exact hasFree_mono _ (p + 1) p (hasFree_subst_low _ 0 (p + 1) _ (ih.2 hr') (by omega))
          (by omega)
      · exact hasFree_subst_low _ 0 p _ ih.1 hp
    · have ih := outruns_hasFree m p r a ha hinv
      have ho := usesParam_occ 0 b hu
      exact ⟨hasFree_subst_occ _ 0 p _ ho ih.1, fun hr => hasFree_subst_occ _ 0 (p + 1) _ ho (ih.2 hr)⟩
  | m, p, r, App (Var y) a, h, hinv | m, p, r, App (App f1 f2) a, h, hinv
  | m, p, r, App (TAbs T f1) a, h, hinv | m, p, r, App (TApp f1 T) a, h, hinv => by
    rw [ps_app (by simp)]
    rw [outruns_app (by simp)] at h
    simp only [Bool.or_eq_true] at h
    simp only [hasFree, Bool.or_eq_true]
    rcases h with h | h
    · have ih := outruns_hasFree m p r _ h hinv
      exact ⟨Or.inl ih.1, fun hr => Or.inl (ih.2 hr)⟩
    · have ih := outruns_hasFree m p r a h hinv
      exact ⟨Or.inr ih.1, fun hr => Or.inr (ih.2 hr)⟩
  | m, p, r, TAbs T b, h, hinv => by
    rw [ps_tabs]
    exact outruns_hasFree m p r b h hinv
  | m, p, r, TApp (TAbs T b) U, h, hinv => by
    rw [ps_tredex]
    have ih := outruns_hasFree m p r (TAbs T b) h hinv
    simp only [ps_tabs, hasFree] at ih
    exact ⟨hasFree_substTyp _ 0 U p ih.1, fun hr => hasFree_substTyp _ 0 U (p + 1) (ih.2 hr)⟩
  | m, p, r, TApp (Var y) U, h, hinv | m, p, r, TApp (Abs T f1) U, h, hinv
  | m, p, r, TApp (App f1 f2) U, h, hinv | m, p, r, TApp (TApp f1 T) U, h, hinv => by
    rw [ps_tapp (by simp)]
    exact outruns_hasFree m p r _ h hinv

/-- A member's buggy reduct (or the input itself, if nothing reduces) has a free variable. -/
theorem member_hasFree (x : Input) (hm : member x = true) : hasFree 0 (ps x.t) = true :=
  (outruns_hasFree 0 0 false x.t hm (Or.inl rfl)).1

/-- On a valid member, the buggy `pstep` fires and its reduct has a free term variable (if
`pstep` did not fire, the input itself would have one, against `Valid`). -/
theorem member_reduct (x : Input) (hv : Valid x) (hm : member x = true) :
    ∃ ty t', getTyp 40 .Empty x.t = some ty ∧ pstep x.t = some t' ∧ hasFree 0 t' = true := by
  have hf := member_hasFree x hm
  unfold Valid at hv
  obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hv
  cases hs : pstep x.t with
  | none =>
    have : ps x.t = x.t := by simp [ps, hs, fromMaybe]
    rw [this] at hf
    rw [getTyp_none_of_hasFree 40 x.t .Empty 0 hf (Nat.zero_le _)] at hty
    cases hty
  | some t' =>
    have : ps x.t = t' := by simp [ps, hs, fromMaybe]
    exact ⟨ty, t', hty, rfl, this ▸ hf⟩

end BS

open BS in
/-- **BS**: on a valid input, `member` implies the property fails on the buggy code. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  obtain ⟨ty, t', hty, hs, hf⟩ := member_reduct x hv hm
  unfold P Etna.Holds SpecSb_subst_var_flip.prop_SinglePreserve
  simp [hty, hs, SpecLibSb_subst_var_flip.mtypeCheck, typeCheck,
    getTyp_none_of_hasFree 1000 t' .Empty 0 hf (Nat.zero_le _)]

end SystemF.Claims.subst_var_flip
