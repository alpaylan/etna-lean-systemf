import EtnaLean.SystemF.Claims.tshift_all_no_incr.Chain
/-!
# SystemF/tshift_all_no_incr: bug soundness (BS)

`∀ x, Valid x → member x = true → ¬ P x`, over the buggy code (its step and its checker).

`spineHit` walks a spine of binders; under it, the step and both types go binder by binder
(`spine`), so it suffices that the reduct's type is never a subtype of the input's at the end of
the spine, for any fuel. There, with `A = ∀X<:S. X` the annotation of the term variable `x`
and `shN` the iterated buggy shift (`shN n A = ∀X<:shN n S. TVar n`):

* `(Λ<:B. chain. x) [τ]` (`leaf_selfVarRedex`, end `x`): with `k` `Λ` in the chain, the input
  gets `chain'. ∀X<:S₂. shN (k+1) τ`, the reduct `chain'. ∀X<:shN k S. TVar k`. The body
  comparison `TVar k <: shN (k+1) τ` goes to the bound of `TVar k`: `S₂` shifted if `k = 0`, the
  chain's outermost bound (substituted, shifted) otherwise.
* `(Λ<:B. chain. x [σ]) [τ]` (end `x [σ]`): the input gets `chain'. shN k τ`, the reduct
  `chain'. tsubst σ 0 τ` if `k = 0`, `chain'. TVar (k-1)` (whose bound is the chain's outermost
  bound) otherwise.
* `(Λ<:(∀X<:S.X). λ:X'. x' [σ]) [τ]` (`leaf_selfBoundRedex`): `τ → τ` against `τ → tsubst σ 0 τ`.
* `(Λ<:B. x) [τ] [σ]` (`leaf_twoTApp`): the input gets `tsubst (shN 1 τ) 0 σ`, the reduct `σ`.

In each case the deciding type, or the spine bound it names (`decidingType`), clashes with `τ`
and `finish` / `subCheck_false_of_clash` conclude. No `Lib` theorem is used.
-/

namespace SystemF.Claims.tshift_all_no_incr
open SystemF Typ Term Env SystemF.Sb_tshift_all_no_incr

/-- The typing environment `Γ` holds the spine's term binders `vs` (innermost first) since the
last type binder: term variable `p` has type `vs[p]`, unshifted. -/
def VarInv (vs : List Typ) (Γ : Env) : Prop := ∀ p a, vs[p]? = some a → getVar Γ p = some a

theorem selfVarAll_some {a s : Typ} (h : selfVarAll a = some s) : a = All s (TVar 0) := by
  unfold selfVarAll at h
  split at h
  · cases h; rfl
  · simp at h

theorem selfVarAt_some {vs : List Typ} {l j : Nat} {s : Typ} (h : selfVarAt vs l j = some s) :
    ∃ p, j = l + p ∧ vs[p]? = some (All s (TVar 0)) := by
  unfold selfVarAt at h
  split at h
  · rename_i hl
    split at h
    · rename_i a ha
      exact ⟨j - l, by omega, by rw [ha, selfVarAll_some h]⟩
    · simp at h
  · simp at h

theorem getTyp_tapp_tabs {f : Nat} {Γ : Env} {B τ T : Typ} {b : Term}
    (h : getTyp f Γ (TApp (TAbs B b) τ) = some T) :
    ∃ Tb, getTyp f (EBound Γ B) b = some Tb ∧ T = tsubst Tb 0 τ := by
  obtain ⟨ty, a, b', hty, hp, rfl⟩ := getTyp_tapp h
  obtain ⟨Tb, hTb, rfl⟩ := getTyp_tabs hty
  have := promoteTVar_nonvar (by simp) hp
  simp only [Typ.All.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  exact ⟨_, hTb, rfl⟩

theorem ne_top_of_clash {e τ : Typ} (h : clash true e τ = true) : τ ≠ Top := by
  rintro rfl; simp [clash_top_right] at h

theorem tvar_ne_shN {k m : Nat} (τ : Typ) (h : k < m) : TVar k ≠ shN m τ := by
  intro he
  obtain ⟨y0, -, hy⟩ := shN_eq_tvar he.symm
  omega

theorem shN_selfVar (n : Nat) (s : Typ) : shN n (All s (TVar 0)) = All (shN n s) (TVar n) := by
  rw [shN_all, shN_tvar, Nat.zero_add]

theorem tsubst_shiftedSelfVar (k : Nat) (X τ : Typ) :
    tsubst (All X (TVar (1 + k))) (0 + k) (shN k τ) =
      All (tsubst X (0 + k) (shN k τ)) (shN (k + 1) τ) := by
  simp [tsubst, shN]

theorem tshift_selfVar (s : Typ) : tshift 0 (All s (TVar 0)) = All (tshift 0 s) (TVar 1) := by
  simp [tshift]

/-! ## The leaves of the spine -/

/-- `(Λ<:B. body) [τ]` with `selfVarRedexBody`. -/
theorem leaf_selfVarRedex {Γ D : Env} {bs vs : List Typ} {B τ : Typ} {body : Term}
    (hv : VarInv vs Γ) (hb : BndInvAt 0 bs D) (h : selfVarRedexBody bs vs body τ = true) :
    pstep body = none ∧ ∀ f1 f2 T T', getTyp f1 Γ (TApp (TAbs B body) τ) = some T →
      getTyp f2 Γ (substTyp body 0 τ) = some T' → ∀ g, subCheck g D T' T = false := by
  unfold selfVarRedexBody at h
  rcases hbc : binderChain body with ⟨l, d, e⟩
  rw [hbc] at h
  obtain ⟨ch, rfl, rfl, rfl⟩ := binderChain_spec body l d e hbc
  have hD := hb.extB (substCh ch 0 τ)
  rw [nT_substCh, Nat.zero_add] at hD
  have hvarR := getVar_ext (substCh ch 0 τ) Γ
  rw [nL_substCh, nT_substCh] at hvarR
  cases e with
  | Var j =>
    rcases hsv : selfVarAt vs (nL ch) j with _ | s
    · simp [hsv] at h
    simp only [hsv] at h
    obtain ⟨p, rfl, hvp⟩ := selfVarAt_some hsv
    have hA := hv p _ hvp
    refine ⟨pstep_wrapT ch _ (by simp [pstep]), ?_⟩
    intro f1 f2 T T' hT hT' g
    obtain ⟨Tb, hTb, rfl⟩ := getTyp_tapp_tabs hT
    obtain ⟨Te, hTe, rfl⟩ := getTyp_wrapT ch _ hTb
    have hTe1 := getTyp_var hTe
    rw [getVar_ext, getVar_ebound, hA] at hTe1
    simp only [Option.map_some, Option.some.injEq, tshift_selfVar, shN_all, shN_tvar] at hTe1
    subst hTe1
    rw [substTyp_wrapT] at hT'
    simp only [substTyp] at hT'
    obtain ⟨Te', hTe', rfl⟩ := getTyp_wrapT _ _ hT'
    have hTe2 := getTyp_var hTe'
    rw [hvarR, hA] at hTe2
    simp only [Option.map_some, Option.some.injEq, shN_selfVar] at hTe2
    subst hTe2
    rw [tsubst_wrapY]
    apply subCheck_wrapY _ _ _ D _ g
    intro g
    rw [tsubst_shiftedSelfVar]
    generalize hS2 : tsubst (shN (nT ch) (tshift 0 s)) (0 + nT ch) (shN (nT ch) τ) = S2
    cases g with
    | zero => simp [subCheck]
    | succ g =>
      simp only [subCheck]
      suffices hx : subCheck g (EBound (extB D (substCh ch 0 τ)) S2) (TVar (nT ch))
          (shN (nT ch + 1) τ) = false by rw [hx, Bool.and_false]
      cases hfd : firstT ch with
      | none =>
        simp only [hfd] at h
        rcases hdt : decidingType bs 0 τ s with _ | e'
        · simp [hdt] at h
        simp only [hdt] at h
        have hk := nT_of_firstT_none hfd
        rw [hk] at hS2 hD ⊢
        cases g with
        | zero => simp [subCheck]
        | succ g =>
          rw [subCheck_tvar (shN_ne_top (ne_top_of_clash h)) (tvar_ne_shN τ (by omega)),
            getBound_ebound_zero]
          refine finish (hD.ebound S2) h (finish_hyp hdt (L := tshift 0 S2) ?_ ?_) g
          · intro _
            rw [← hS2]
            exact ((ren_tshift 0 s).inst.trans (inst_tsubst _ _ _)).trans (ren_tshift 0 _).inst
          · intro n hn
            subst hn
            rw [← hS2]
            simp [shN, tshift, tsubst]
            omega
      | some c =>
        simp only [hfd] at h
        rcases hdt : decidingType bs 1 τ c with _ | e'
        · simp [hdt] at h
        simp only [hdt] at h
        obtain ⟨k, hk⟩ := nT_of_firstT_some hfd
        have hc := getBound_extB_firstT
          (show firstT (substCh ch 0 τ) = some (tsubst c 0 τ) by simp [firstT_substCh, hfd]) D
        rw [nT_substCh, hk, Nat.add_sub_cancel] at hc
        rw [hk] at hD ⊢
        cases g with
        | zero => simp [subCheck]
        | succ g =>
          rw [subCheck_tvar (shN_ne_top (ne_top_of_clash h)) (tvar_ne_shN τ (by omega)),
            getBound_ebound_succ, hc]
          refine finish (hD.ebound S2) h
            (finish_hyp hdt (L := tshift 0 (shN (k + 1) (tsubst c 0 τ))) ?_ ?_) g
          · intro _
            exact ((inst_tsubst c 0 τ).trans (ren_shN _ _).inst).trans (ren_tshift 0 _).inst
          · intro n hn
            subst hn
            simp [shN_tvar, tshift, tsubst]
            omega
  | TApp t σ =>
    cases t with
    | Var j =>
      rcases hsv : selfVarAt vs (nL ch) j with _ | s
      · simp [hsv] at h
      simp only [hsv] at h
      rcases hdt : decidingType bs 1 τ ((firstT ch).getD σ) with _ | e'
      · simp [hdt] at h
      simp only [hdt] at h
      obtain ⟨p, rfl, hvp⟩ := selfVarAt_some hsv
      have hA := hv p _ hvp
      refine ⟨pstep_wrapT ch _ (by simp [pstep]), ?_⟩
      intro f1 f2 T T' hT hT' g
      obtain ⟨Tb, hTb, rfl⟩ := getTyp_tapp_tabs hT
      obtain ⟨Te, hTe, rfl⟩ := getTyp_wrapT ch _ hTb
      have hx1 := getVar_ext ch (EBound Γ B) p
      rw [getVar_ebound, hA] at hx1
      simp only [Option.map_some, tshift_selfVar, shN_all, shN_tvar] at hx1
      have hTe1 := getTyp_tapp_selfVar hx1 hTe
      subst hTe1
      rw [substTyp_wrapT] at hT'
      simp only [substTyp] at hT'
      obtain ⟨Te', hTe', rfl⟩ := getTyp_wrapT _ _ hT'
      have hx2 := hvarR p
      rw [hA] at hx2
      simp only [Option.map_some, shN_selfVar] at hx2
      have hTe2 := getTyp_tapp_selfVar hx2 hTe'
      subst hTe2
      rw [tsubst_wrapY]
      apply subCheck_wrapY _ _ _ D _ g
      intro g
      have hin : tsubst (tsubst (TVar (1 + nT ch)) 0 σ) (0 + nT ch) (shN (nT ch) τ) =
          shN (nT ch) τ := by simp [tsubst]
      rw [hin]
      cases hfd : firstT ch with
      | none =>
        simp only [hfd, Option.getD_none] at hdt
        have hk := nT_of_firstT_none hfd
        rw [hk] at hD ⊢
        refine finish hD h (finish_hyp hdt ?_ ?_) g
        · intro _
          simp only [tsubst, Nat.lt_irrefl, ↓reduceIte, shN]
          exact inst_tsubst σ 0 τ
        · intro n hn
          subst hn
          simp [tsubst]
      | some c =>
        simp only [hfd, Option.getD_some] at hdt
        obtain ⟨k, hk⟩ := nT_of_firstT_some hfd
        have hc := getBound_extB_firstT
          (show firstT (substCh ch 0 τ) = some (tsubst c 0 τ) by simp [firstT_substCh, hfd]) D
        rw [nT_substCh, hk, Nat.add_sub_cancel] at hc
        rw [hk] at hD ⊢
        have hv0 : tsubst (TVar (k + 1)) 0 (tsubst σ (0 + (k + 1)) (shN (k + 1) τ)) =
            TVar k := by simp [tsubst]
        rw [hv0]
        cases g with
        | zero => simp [subCheck]
        | succ g =>
          rw [subCheck_tvar (shN_ne_top (ne_top_of_clash h)) (tvar_ne_shN τ (by omega)), hc]
          refine finish hD h (finish_hyp hdt (L := shN (k + 1) (tsubst c 0 τ)) ?_ ?_) g
          · intro _
            exact (inst_tsubst c 0 τ).trans (ren_shN _ _).inst
          · intro n hn
            subst hn
            simp [shN_tvar, tsubst]
    | _ => simp at h
  | _ => simp at h

/-- `(Λ<:B. body) [τ]` with `selfBoundRedex`: `(Λ<:(∀X<:S.X). λ:X'. x' [σ]) [τ]`. -/
theorem leaf_selfBoundRedex {Γ D : Env} {B τ : Typ} {body : Term}
    (h : selfBoundRedex B body τ = true) :
    pstep body = none ∧ ∀ f1 f2 T T', getTyp f1 Γ (TApp (TAbs B body) τ) = some T →
      getTyp f2 Γ (substTyp body 0 τ) = some T' → ∀ g, subCheck g D T' T = false := by
  unfold selfBoundRedex at h
  split at h
  · rename_i SB σ S' hB hτ
    rw [selfVarAll_some hB]
    rw [selfVarAll_some hτ] at h ⊢
    refine ⟨by simp [pstep], ?_⟩
    intro f1 f2 T T' hT hT' g
    obtain ⟨Tb, hTb, rfl⟩ := getTyp_tapp_tabs hT
    obtain ⟨Tx, hTx, rfl⟩ := getTyp_abs hTb
    obtain ⟨ty, a, b, hty, hp, rfl⟩ := getTyp_tapp hTx
    have hty' := getTyp_var hty
    simp only [getVar, Option.some.injEq] at hty'
    subst hty'
    obtain ⟨f', bnd, -, hbnd, hp'⟩ := promoteTVar_tvar hp
    rw [getBound_evar, getBound_ebound_zero, tshift_selfVar] at hbnd
    cases hbnd
    have := promoteTVar_nonvar (by simp) hp'
    simp only [Typ.All.injEq] at this
    obtain ⟨-, rfl⟩ := this
    simp only [substTyp] at hT'
    obtain ⟨Tx', hTx', rfl⟩ := getTyp_abs hT'
    have hx : getVar (EVar Γ (tsubst (TVar 0) 0 (All S' (TVar 0)))) 0 = some (All S' (TVar 0)) := by
      simp [getVar, tsubst]
    have := getTyp_tapp_selfVar hx hTx'
    subst this
    cases g with
    | zero => simp [subCheck]
    | succ g =>
      rw [show tsubst (TVar 1) 0 σ = TVar 0 by simp [tsubst]]
      simp only [tsubst, Nat.lt_irrefl, ↓reduceIte, subCheck]
      rw [subCheck_false_of_clash g true σ _ _ _ D h
        ⟨inst_tsubst σ 0 _, Ren.refl _⟩, Bool.and_false]
  · simp at h

/-- `(Λ<:B. x) [τ] [σ]`, `x` a spine term binder annotated `∀X<:S. X`, `clash false σ τ`. -/
theorem leaf_twoTApp {Γ D : Env} {vs : List Typ} {B τ σ : Typ} {j : Nat} (hv : VarInv vs Γ)
    (hj : (selfVarAt vs 0 j).isSome = true) (hcl : clash false σ τ = true) :
    ∀ f1 f2 T T', getTyp f1 Γ (TApp (TApp (TAbs B (Var j)) τ) σ) = some T →
      getTyp f2 Γ (TApp (Var j) σ) = some T' → ∀ g, subCheck g D T' T = false := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hj
  obtain ⟨p, rfl, hvp⟩ := selfVarAt_some hs
  rw [Nat.zero_add]
  have hA := hv p _ hvp
  intro f1 f2 T T' hT hT' g
  obtain ⟨ty, a, b, hty, hp, rfl⟩ := getTyp_tapp hT
  obtain ⟨Tb, hTb, rfl⟩ := getTyp_tapp_tabs hty
  have hTb' := getTyp_var hTb
  rw [getVar_ebound, hA] at hTb'
  simp only [Option.map_some, Option.some.injEq, tshift_selfVar] at hTb'
  subst hTb'
  have := promoteTVar_nonvar (by simp [tsubst]) hp
  simp only [tsubst, Nat.lt_irrefl, ↓reduceIte, Typ.All.injEq] at this
  obtain ⟨-, rfl⟩ := this
  have := getTyp_tapp_selfVar hA hT'
  subst this
  exact subCheck_false_of_clash g false _ τ _ _ D hcl
    ⟨Ren.refl _, (ren_tshift 0 τ).inst.trans (inst_tsubst _ _ _)⟩

/-! ## The spine -/

theorem spine (t : Term) : ∀ (bs vs : List Typ) (Γ D : Env), spineHit bs vs t = true →
    VarInv vs Γ → BndInvAt 0 bs D →
    (∃ t', pstep t = some t') ∧
      ∀ f1 f2 T t' T', getTyp f1 Γ t = some T → pstep t = some t' →
        getTyp f2 Γ t' = some T' → ∀ g, subCheck g D T' T = false := by
  induction t with
  | Abs a b ih =>
    intro bs vs Γ D h hv hb
    simp only [spineHit] at h
    have hv' : VarInv (a :: vs) (EVar Γ a) := by
      intro p a' hp
      cases p with
      | zero => simpa [getVar] using hp
      | succ p => rw [getVar_evar_succ]; exact hv p a' (by simpa using hp)
    obtain ⟨⟨b', hb'⟩, hsub⟩ := ih bs (a :: vs) (EVar Γ a) D h hv' hb
    refine ⟨⟨Abs a b', by simp [pstep, hb']⟩, ?_⟩
    intro f1 f2 T t' T' hT hst hT' g
    simp only [pstep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hst
    obtain ⟨b'', hb'', rfl⟩ := hst
    obtain ⟨Tb, hTb, rfl⟩ := getTyp_abs hT
    obtain ⟨Tb', hTb', rfl⟩ := getTyp_abs hT'
    cases g with
    | zero => simp [subCheck]
    | succ g => simp [subCheck, hsub f1 f2 Tb b'' Tb' hTb hb'' hTb' g]
  | TAbs c b ih =>
    intro bs vs Γ D h hv hb
    simp only [spineHit] at h
    obtain ⟨⟨b', hb'⟩, hsub⟩ :=
      ih (c :: bs) [] (EBound Γ c) (EBound D c) h (by intro p a hp; simp at hp) (hb.cons c)
    refine ⟨⟨TAbs c b', by simp [pstep, hb']⟩, ?_⟩
    intro f1 f2 T t' T' hT hst hT' g
    simp only [pstep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hst
    obtain ⟨b'', hb'', rfl⟩ := hst
    obtain ⟨Tb, hTb, rfl⟩ := getTyp_tabs hT
    obtain ⟨Tb', hTb', rfl⟩ := getTyp_tabs hT'
    cases g with
    | zero => simp [subCheck]
    | succ g => simp [subCheck, hsub f1 f2 Tb b'' Tb' hTb hb'' hTb' g]
  | TApp t1 τ _ =>
    intro bs vs Γ D h hv hb
    cases t1 with
    | TAbs B body =>
      simp only [spineHit, Bool.or_eq_true] at h
      have hleaf := h.elim (leaf_selfVarRedex (B := B) hv hb) (leaf_selfBoundRedex (Γ := Γ) (D := D))
      obtain ⟨hbody, hsub⟩ := hleaf
      have hst : pstep (TApp (TAbs B body) τ) = some (substTyp body 0 τ) := by
        simp [pstep, hbody, fromMaybe]
      refine ⟨⟨_, hst⟩, ?_⟩
      intro f1 f2 T t' T' hT hst' hT'
      rw [hst, Option.some.injEq] at hst'
      subst hst'
      exact hsub f1 f2 T T' hT hT'
    | TApp t11 σ0 =>
      cases t11 with
      | TAbs B body0 =>
        cases body0 with
        | Var j =>
          simp only [spineHit, Bool.and_eq_true] at h
          have hst : pstep (TApp (TApp (TAbs B (Var j)) σ0) τ) = some (TApp (Var j) τ) := by
            simp [pstep, fromMaybe, substTyp]
          refine ⟨⟨_, hst⟩, ?_⟩
          intro f1 f2 T t' T' hT hst' hT'
          rw [hst, Option.some.injEq] at hst'
          subst hst'
          exact leaf_twoTApp hv h.1 h.2 f1 f2 T T' hT hT'
        | _ => simp [spineHit] at h
      | _ => simp [spineHit] at h
    | _ => simp [spineHit] at h
  | Var _ | App _ _ => intro bs vs Γ D h; simp [spineHit] at h

/-! ## Bug soundness -/

theorem bs : ∀ x : Input, Valid x → member x = true → ¬ P x := by
  intro x hval hm
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hval
  obtain ⟨⟨t', hst⟩, hsub⟩ := spine x.t [] [] .Empty .Empty hm (by intro p a hp; simp at hp)
    (by intro i b hb; simp [getBound] at hb)
  unfold P Etna.Holds SpecSb_tshift_all_no_incr.prop_SinglePreserve
  rw [hT]
  simp only [SpecLibSb_tshift_all_no_incr.mtypeCheck, hst, typeCheck, ne_eq, Option.some.injEq]
  split
  · rename_i T' hT'
    simp [hsub 40 1000 T t' T' hT hst hT' 1000]
  · simp

end SystemF.Claims.tshift_all_no_incr
