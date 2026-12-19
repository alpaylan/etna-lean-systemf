import EtnaLean.SystemF.Claims.shift_typ_tabs_no_incr.Pred
/-!
# SystemF/shift_typ_tabs_no_incr: bug soundness

Every valid member of b has a reduct that the buggy checker rejects: `getTyp f .Empty t' = none`
at **every** fuel `f`, so `typeCheck` is `false` and `P` fails. The proof uses only the buggy
code's definitions (`SystemF.Sb_shift_typ_tabs_no_incr`), no `Lib` theorem.

Plan. b's Boolean functions stop at redexes; the parallel step only rewrites redexes, so each of
them is turned into an inductive relation on the *stepped* subterm (`pF t = fromMaybe t (pstep t)`)
that ignores redex status:
* `UseG b j e`: `e` contains `App (Var j) u` or `TApp (Var j) ty` that the bound `b` blocks
  (from `blockedUse`; `useG_of_blockedUse`);
* `ArgG k outs bs A`: `A` contains `Abs (TVar i) e` where the binder `i + k` of `bs ++ outs`
  (`lookupB`) has a bound `b` with `UseG b 0 e` (from `argHit`, dropping its `i < bs.length`);
* `BodyG arg x k outs body`: `body` contains `Var x` under `k` type binders with
  `ArgG k outs [] arg` (from `bodyHit`).
`subst` pushes the argument under `shift 0` (term binders, harmless: `ArgG_shift`) and the buggy
`shiftTyp 0` (type binders), which adds one to every annotation's free type variables including
the argument-local ones: `ArgG (k+1) .. A → ArgG k .. (shiftTyp 0 A)` (`ArgG.under_shiftTyp`). At the
occurrence `k = 0`, i.e. the annotation `TVar i` now names binder `i` of the reduct's environment,
whose bound (`Res`, the chain `promoteTVar` follows) has the shape b judged blocking. Then
`UseG.getTyp_none` shows the use has no type, and `getTyp` fails on any term with an untypable
subterm.
-/

namespace SystemF.Claims.shift_typ_tabs_no_incr.BS
open SystemF Typ Term Env SystemF.Sb_shift_typ_tabs_no_incr

/-! ## The parallel step on a subterm -/

/-- The parallel step's image of a subterm, as `pstep` uses it for redex parts. -/
def pF (t : Term) : Term := fromMaybe t (pstep t)

theorem pF_abs (ty : Typ) (t : Term) : pF (Abs ty t) = Abs ty (pF t) := by
  unfold pF; rw [pstep.eq_1]; cases pstep t <;> rfl

theorem pF_tabs (ty : Typ) (t : Term) : pF (TAbs ty t) = TAbs ty (pF t) := by
  unfold pF; rw [pstep.eq_4]; cases pstep t <;> rfl

theorem pF_app {t : Term} (u : Term) (h : ∀ a b, t ≠ Abs a b) :
    pF (App t u) = App (pF t) (pF u) := by
  unfold pF; rw [pstep.eq_3 _ _ (fun a b hab => h a b hab)]
  cases pstep t <;> cases pstep u <;> rfl

theorem pF_tapp {t : Term} (ty : Typ) (h : ∀ a b, t ≠ TAbs a b) :
    pF (TApp t ty) = TApp (pF t) ty := by
  unfold pF; rw [pstep.eq_6 _ _ (fun a b hab => h a b hab)]
  cases pstep t <;> rfl

/-! ## Shapes of bounds -/

/-- `r` and `b` block the same uses. -/
def SameShape (r b : Typ) : Prop :=
  (∀ j u, blocksApp r j u = blocksApp b j u) ∧ (∀ ty, blocksTApp r ty = blocksTApp b ty)

theorem SameShape.refl (b : Typ) : SameShape b b := ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem SameShape.trans {a b c : Typ} (h1 : SameShape a b) (h2 : SameShape b c) : SameShape a c :=
  ⟨fun j u => (h1.1 j u).trans (h2.1 j u), fun ty => (h1.2 ty).trans (h2.2 ty)⟩

theorem SameShape.symm {a b : Typ} (h : SameShape a b) : SameShape b a :=
  ⟨fun j u => (h.1 j u).symm, fun ty => (h.2 ty).symm⟩

theorem tshift_TVar (c y : Nat) : ∃ y', tshift c (TVar y) = TVar y' := by
  unfold tshift; split <;> exact ⟨_, rfl⟩

theorem tshift_not_TVar {c : Nat} {ty : Typ} (h : ∀ m, ty ≠ TVar m) : ∀ m, tshift c ty ≠ TVar m := by
  cases ty with
  | TVar y => exact absurd rfl (h y)
  | _ => intro m hm; cases hm

theorem tshift_zero_TVar (m : Nat) : tshift 0 (TVar m) = TVar (m + 1) := by
  simp [tshift, Nat.add_comm]

theorem blocksApp_tshift (c : Nat) (b : Typ) (j : Nat) (u : Term) :
    blocksApp (tshift c b) j u = blocksApp b j u := by
  cases b with
  | Top => rfl
  | TVar y => obtain ⟨y', hy⟩ := tshift_TVar c y; rw [hy]; rfl
  | All b1 b2 => rfl
  | Arr d r =>
    show blocksApp (Arr (tshift c d) (tshift c r)) j u = _
    cases d with
    | TVar y => obtain ⟨y', hy⟩ := tshift_TVar c y; rw [hy]; cases u <;> rfl
    | _ => cases u <;> rfl

theorem blocksTApp_tshift (c : Nat) (b ty : Typ) :
    blocksTApp (tshift c b) ty = blocksTApp b ty := by
  cases b with
  | Top => rfl
  | TVar y => obtain ⟨y', hy⟩ := tshift_TVar c y; rw [hy]; rfl
  | Arr d r => rfl
  | All b1 b2 =>
    show blocksTApp (All (tshift c b1) (tshift (1 + c) b2)) ty = _
    cases b1 with
    | TVar y => obtain ⟨y', hy⟩ := tshift_TVar c y; rw [hy]; cases ty <;> rfl
    | _ => cases ty <;> rfl

theorem blocksTApp_tshift_arg (c : Nat) (b ty : Typ) :
    blocksTApp b (tshift c ty) = blocksTApp b ty := by
  cases ty with
  | Top => rfl
  | TVar y => obtain ⟨y', hy⟩ := tshift_TVar c y; rw [hy]; cases b <;> rfl
  | Arr a a' =>
    show blocksTApp b (Arr (tshift c a) (tshift c a')) = _
    cases b with
    | All b1 _ => cases b1 <;> rfl
    | _ => rfl
  | All a a' =>
    show blocksTApp b (All (tshift c a) (tshift (1 + c) a')) = _
    cases b with
    | All b1 _ => cases b1 <;> rfl
    | _ => rfl

theorem SameShape.tshift (c : Nat) (b : Typ) : SameShape (tshift c b) b :=
  ⟨blocksApp_tshift c b, blocksTApp_tshift c b⟩

/-- `blocksApp` reads `u` only through its head (`Abs`, `TAbs`, or the variable `j`). -/
theorem blocksApp_transfer {b : Typ} {j : Nat} {u u' : Term} (h : blocksApp b j u = true)
    (habs : ∀ a s, u = Abs a s → ∃ a' s', u' = Abs a' s')
    (htabs : ∀ a s, u = TAbs a s → ∃ a' s', u' = TAbs a' s')
    (hvar : u = Var j → u' = Var j) : blocksApp b j u' = true := by
  cases b with
  | Top => rfl
  | All _ _ => rfl
  | TVar _ => exact absurd h (by simp [blocksApp])
  | Arr d r =>
    cases u with
    | Abs a s =>
      obtain ⟨a', s', rfl⟩ := habs a s rfl
      cases d <;> simp_all [blocksApp]
    | TAbs a s =>
      obtain ⟨a', s', rfl⟩ := htabs a s rfl
      cases d <;> simp_all [blocksApp]
    | Var n =>
      cases d <;> simp [blocksApp] at h
      subst h; rw [hvar rfl]; simp [blocksApp]
    | App _ _ => cases d <;> simp [blocksApp] at h
    | TApp _ _ => cases d <;> simp [blocksApp] at h

/-! ## Uses blocked by a bound -/

/-- `e` contains a use of the variable `j` that the bound `b` blocks (at any depth, through
redexes too). -/
inductive UseG (b : Typ) : Nat → Term → Prop
  | app {j : Nat} {u : Term} : blocksApp b j u = true → UseG b j (App (Var j) u)
  | tapp {j : Nat} {ty : Typ} : blocksTApp b ty = true → UseG b j (TApp (Var j) ty)
  | abs {j : Nat} {ty : Typ} {t : Term} : UseG b (j + 1) t → UseG b j (Abs ty t)
  | tabs {j : Nat} {ty : Typ} {t : Term} : UseG b j t → UseG b j (TAbs ty t)
  | appL {j : Nat} {t u : Term} : UseG b j t → UseG b j (App t u)
  | appR {j : Nat} {t u : Term} : UseG b j u → UseG b j (App t u)
  | tappL {j : Nat} {t : Term} {ty : Typ} : UseG b j t → UseG b j (TApp t ty)

theorem UseG.not_TVar {b : Typ} {j : Nat} {e : Term} (h : UseG b j e) : ∀ m, b ≠ TVar m := by
  induction h with
  | app hb => intro m hm; subst hm; simp [blocksApp] at hb
  | tapp hb => intro m hm; subst hm; simp [blocksTApp] at hb
  | _ => assumption

theorem UseG.shape {b r : Typ} {j : Nat} {e : Term} (h : UseG b j e) (hs : SameShape b r) :
    UseG r j e := by
  induction h with
  | app hb => exact .app ((hs.1 _ _).symm.trans hb)
  | tapp hb => exact .tapp ((hs.2 _).symm.trans hb)
  | abs _ ih => exact .abs ih
  | tabs _ ih => exact .tabs ih
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih
  | tappL _ ih => exact .tappL ih

theorem blockedUse_app {b : Typ} {j : Nat} {t : Term} (u : Term) (h1 : ∀ a s, t ≠ Abs a s)
    (h2 : ∀ n, t ≠ Var n) : blockedUse b j (App t u) = (blockedUse b j t || blockedUse b j u) := by
  cases t with
  | Abs a s => exact absurd rfl (h1 a s)
  | Var n => exact absurd rfl (h2 n)
  | _ => rfl

theorem blockedUse_tapp {b : Typ} {j : Nat} {t : Term} (ty : Typ) (h1 : ∀ a s, t ≠ TAbs a s)
    (h2 : ∀ n, t ≠ Var n) : blockedUse b j (TApp t ty) = blockedUse b j t := by
  cases t with
  | TAbs a s => exact absurd rfl (h1 a s)
  | Var n => exact absurd rfl (h2 n)
  | _ => rfl

theorem useG_of_blockedUse {b : Typ} (e : Term) :
    ∀ {j : Nat}, blockedUse b j e = true → UseG b j (pF e) := by
  induction e with
  | Var n => intro j h; simp [blockedUse] at h
  | Abs ty t ih => intro j h; rw [pF_abs]; exact .abs (ih h)
  | TAbs ty t ih => intro j h; rw [pF_tabs]; exact .tabs (ih h)
  | App t u iht ihu =>
    intro j h
    by_cases hA : ∃ a s, t = Abs a s
    · obtain ⟨a, s, rfl⟩ := hA; simp [blockedUse] at h
    have h1 : ∀ a s, t ≠ Abs a s := fun a s e => hA ⟨a, s, e⟩
    rw [pF_app u h1]
    by_cases hV : ∃ n, t = Var n
    · obtain ⟨n, rfl⟩ := hV
      simp only [blockedUse, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hb⟩ | h
      · refine .app (blocksApp_transfer hb ?_ ?_ ?_)
        · rintro a s rfl; exact ⟨_, _, pF_abs a s⟩
        · rintro a s rfl; exact ⟨_, _, pF_tabs a s⟩
        · rintro rfl; rfl
      · exact .appR (ihu h)
    · have h2 : ∀ n, t ≠ Var n := fun n e => hV ⟨n, e⟩
      rw [blockedUse_app u h1 h2, Bool.or_eq_true] at h
      rcases h with h | h
      · exact .appL (iht h)
      · exact .appR (ihu h)
  | TApp t ty iht =>
    intro j h
    by_cases hA : ∃ a s, t = TAbs a s
    · obtain ⟨a, s, rfl⟩ := hA; simp [blockedUse] at h
    have h1 : ∀ a s, t ≠ TAbs a s := fun a s e => hA ⟨a, s, e⟩
    rw [pF_tapp ty h1]
    by_cases hV : ∃ n, t = Var n
    · obtain ⟨n, rfl⟩ := hV
      simp only [blockedUse, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hb⟩ := h
      exact .tapp hb
    · have h2 : ∀ n, t ≠ Var n := fun n e => hV ⟨n, e⟩
      rw [blockedUse_tapp ty h1 h2] at h
      exact .tappL (iht h)

/-! ### `UseG` under `shift` and the buggy `shiftTyp` -/

theorem shift_var_lt {c j : Nat} (h : j < c) : shift (c : Int) (Var j) = Var j := by
  simp [shift]; omega

theorem shift_abs (c : Nat) (ty : Typ) (t : Term) :
    shift (c : Int) (Abs ty t) = Abs ty (shift ((1 + c : Nat) : Int) t) := by
  simp [shift]

theorem UseG.under_shift {b : Typ} {j : Nat} {e : Term} (h : UseG b j e) :
    ∀ {c : Nat}, j < c → UseG b j (shift (c : Int) e) := by
  induction h with
  | @app j u hb =>
    intro c hc
    show UseG b j (App (shift (c : Int) (Var j)) (shift (c : Int) u))
    rw [shift_var_lt hc]
    refine .app (blocksApp_transfer hb ?_ ?_ ?_)
    · rintro a s rfl; exact ⟨_, _, rfl⟩
    · rintro a s rfl; exact ⟨_, _, rfl⟩
    · rintro rfl; exact shift_var_lt hc
  | @tapp j ty hb =>
    intro c hc
    show UseG b j (TApp (shift (c : Int) (Var j)) ty)
    rw [shift_var_lt hc]
    exact .tapp hb
  | abs _ ih => intro c hc; rw [shift_abs]; exact .abs (ih (by omega))
  | tabs _ ih => intro c hc; exact .tabs (ih hc)
  | appL _ ih => intro c hc; exact .appL (ih hc)
  | appR _ ih => intro c hc; exact .appR (ih hc)
  | tappL _ ih => intro c hc; exact .tappL (ih hc)

theorem UseG.under_shiftTyp {b : Typ} {j : Nat} {e : Term} (h : UseG b j e) (x : Nat) :
    UseG b j (shiftTyp x e) := by
  induction h with
  | @app j u hb =>
    refine .app (blocksApp_transfer hb ?_ ?_ ?_)
    · rintro a s rfl; exact ⟨_, _, rfl⟩
    · rintro a s rfl; exact ⟨_, _, rfl⟩
    · rintro rfl; rfl
  | @tapp j ty hb => exact .tapp ((blocksTApp_tshift_arg x b ty).trans hb)
  | abs _ ih => exact .abs ih
  | tabs _ ih => exact .tabs ih
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih
  | tappL _ ih => exact .tappL ih

/-! ## The argument side -/

/-- The bound `argHit` reads for the annotation `TVar i`: binder `i + k` of `bs ++ outs`. -/
def lookupB (k : Nat) (outs bs : List Typ) (i : Nat) : Option Typ :=
  if i + k < bs.length then bs[i + k]? else resolveBound (outs.length + 1) outs (i + k - bs.length)

/-- `A` contains an abstraction `Abs (TVar i) e` whose annotation, read `k` binders too far out
(`lookupB`), has a bound blocking a use of its variable in `e` (at any depth). -/
inductive ArgG (k : Nat) (outs : List Typ) : List Typ → Term → Prop
  | hit {bs : List Typ} {i : Nat} {e : Term} {b : Typ} :
      lookupB k outs bs i = some b → UseG b 0 e → ArgG k outs bs (Abs (TVar i) e)
  | abs {bs : List Typ} {ty : Typ} {e : Term} : ArgG k outs bs e → ArgG k outs bs (Abs ty e)
  | tabs {bs : List Typ} {c : Typ} {t : Term} : ArgG k outs (c :: bs) t → ArgG k outs bs (TAbs c t)
  | appL {bs : List Typ} {t u : Term} : ArgG k outs bs t → ArgG k outs bs (App t u)
  | appR {bs : List Typ} {t u : Term} : ArgG k outs bs u → ArgG k outs bs (App t u)
  | tappL {bs : List Typ} {t : Term} {ty : Typ} : ArgG k outs bs t → ArgG k outs bs (TApp t ty)

theorem argHit_absTVar (k : Nat) (outs bs : List Typ) (i : Nat) (e : Term) :
    argHit k outs bs (Abs (TVar i) e) =
      ((i < bs.length && (match lookupB k outs bs i with
        | some b => blockedUse b 0 e
        | none => false)) || argHit k outs bs e) := rfl

theorem argHit_app {k : Nat} {outs bs : List Typ} {t : Term} (u : Term) (h1 : ∀ a s, t ≠ Abs a s) :
    argHit k outs bs (App t u) = (argHit k outs bs t || argHit k outs bs u) := by
  cases t with
  | Abs a s => exact absurd rfl (h1 a s)
  | _ => rfl

theorem argHit_tapp {k : Nat} {outs bs : List Typ} {t : Term} (ty : Typ)
    (h1 : ∀ a s, t ≠ TAbs a s) : argHit k outs bs (TApp t ty) = argHit k outs bs t := by
  cases t with
  | TAbs a s => exact absurd rfl (h1 a s)
  | _ => rfl

theorem argG_of_argHit {k : Nat} {outs : List Typ} (A : Term) :
    ∀ {bs : List Typ}, argHit k outs bs A = true → ArgG k outs bs (pF A) := by
  induction A with
  | Var n => intro bs h; simp [argHit] at h
  | Abs ty e ih =>
    intro bs h
    rw [pF_abs]
    cases ty with
    | TVar i =>
      rw [argHit_absTVar, Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Bool.and_eq_true] at h
        revert h
        cases hl : lookupB k outs bs i with
        | none => simp
        | some b => intro h; exact .hit hl (useG_of_blockedUse e h.2)
      · exact .abs (ih h)
    | Top => exact .abs (ih h)
    | Arr _ _ => exact .abs (ih h)
    | All _ _ => exact .abs (ih h)
  | TAbs c t ih => intro bs h; rw [pF_tabs]; exact .tabs (ih h)
  | App t u iht ihu =>
    intro bs h
    by_cases hA : ∃ a s, t = Abs a s
    · obtain ⟨a, s, rfl⟩ := hA; simp [argHit] at h
    have h1 : ∀ a s, t ≠ Abs a s := fun a s e => hA ⟨a, s, e⟩
    rw [pF_app u h1]
    rw [argHit_app u h1, Bool.or_eq_true] at h
    rcases h with h | h
    · exact .appL (iht h)
    · exact .appR (ihu h)
  | TApp t ty iht =>
    intro bs h
    by_cases hA : ∃ a s, t = TAbs a s
    · obtain ⟨a, s, rfl⟩ := hA; simp [argHit] at h
    have h1 : ∀ a s, t ≠ TAbs a s := fun a s e => hA ⟨a, s, e⟩
    rw [pF_tapp ty h1]
    rw [argHit_tapp ty h1] at h
    exact .tappL (iht h)

theorem ArgG.under_shift {k : Nat} {outs bs : List Typ} {A : Term} (h : ArgG k outs bs A) :
    ∀ {c : Nat}, ArgG k outs bs (shift (c : Int) A) := by
  induction h with
  | hit hl hu => intro c; rw [shift_abs]; exact .hit hl (hu.under_shift (by omega))
  | abs _ ih => intro c; rw [shift_abs]; exact .abs ih
  | tabs _ ih => intro c; exact .tabs ih
  | appL _ ih => intro c; exact .appL ih
  | appR _ ih => intro c; exact .appR ih
  | tappL _ ih => intro c; exact .tappL ih

/-- Lists of bounds with the same shapes, entry by entry. -/
def BsRel : List Typ → List Typ → Prop
  | [], [] => True
  | b :: bs, b' :: bs' => SameShape b b' ∧ BsRel bs bs'
  | _, _ => False

theorem BsRel.length : ∀ {bs bs' : List Typ}, BsRel bs bs' → bs.length = bs'.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [BsRel.length h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem BsRel.get : ∀ {bs bs' : List Typ} {n : Nat} {b : Typ}, BsRel bs bs' → bs[n]? = some b →
    ∃ b', bs'[n]? = some b' ∧ SameShape b b'
  | [], [], _, _, _, h => by simp at h
  | b0 :: _, b0' :: _, 0, b, hr, h => by
    simp at h; subst h; exact ⟨b0', rfl, hr.1⟩
  | _ :: _, _ :: _, n + 1, _, hr, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact BsRel.get hr.2 h
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem lookupB_shiftTyp {k : Nat} {outs bs bs' : List Typ} {i : Nat} {b : Typ}
    (h : lookupB (k + 1) outs bs i = some b) (hr : BsRel bs bs') :
    ∃ b', lookupB k outs bs' (i + 1) = some b' ∧ SameShape b b' := by
  unfold lookupB at h ⊢
  rw [← hr.length, show i + 1 + k = i + (k + 1) by omega]
  split
  · next hlt => simp only [hlt, ↓reduceIte] at h; exact hr.get h
  · next hlt => simp only [hlt, ↓reduceIte] at h; exact ⟨b, h, SameShape.refl b⟩

theorem shiftTyp_absTVar (i : Nat) (e : Term) :
    shiftTyp 0 (Abs (TVar i) e) = Abs (TVar (i + 1)) (shiftTyp 0 e) := by
  simp [shiftTyp, tshift_zero_TVar]

/-- The buggy `shiftTyp 0` moves every annotation one binder out, the argument-local ones too. -/
theorem ArgG.under_shiftTyp {k : Nat} {outs bs : List Typ} {A : Term} (h : ArgG (k + 1) outs bs A) :
    ∀ {bs' : List Typ}, BsRel bs bs' → ArgG k outs bs' (shiftTyp 0 A) := by
  induction h with
  | hit hl hu =>
    intro bs' hr
    obtain ⟨b', hl', hs⟩ := lookupB_shiftTyp hl hr
    rw [shiftTyp_absTVar]
    exact .hit hl' ((hu.shape hs).under_shiftTyp 0)
  | abs _ ih => intro bs' hr; exact .abs (ih hr)
  | @tabs bs c t _ ih =>
    intro bs' hr
    exact .tabs (ih (bs' := tshift 0 c :: bs') ⟨(SameShape.tshift 0 c).symm, hr⟩)
  | appL _ ih => intro bs' hr; exact .appL (ih hr)
  | appR _ ih => intro bs' hr; exact .appR (ih hr)
  | tappL _ ih => intro bs' hr; exact .tappL (ih hr)

/-! ## The body side -/

/-- `body` contains the variable `x` under `k` type binders (bounds `outs`, innermost first) with
`ArgG k outs [] arg`. -/
inductive BodyG (arg : Term) : Nat → Nat → List Typ → Term → Prop
  | var {x k : Nat} {outs : List Typ} : ArgG k outs [] arg → BodyG arg x k outs (Var x)
  | abs {x k : Nat} {outs : List Typ} {ty : Typ} {t : Term} :
      BodyG arg (x + 1) k outs t → BodyG arg x k outs (Abs ty t)
  | tabs {x k : Nat} {outs : List Typ} {c : Typ} {t : Term} :
      BodyG arg x (k + 1) (c :: outs) t → BodyG arg x k outs (TAbs c t)
  | appL {x k : Nat} {outs : List Typ} {t u : Term} :
      BodyG arg x k outs t → BodyG arg x k outs (App t u)
  | appR {x k : Nat} {outs : List Typ} {t u : Term} :
      BodyG arg x k outs u → BodyG arg x k outs (App t u)
  | tappL {x k : Nat} {outs : List Typ} {t : Term} {ty : Typ} :
      BodyG arg x k outs t → BodyG arg x k outs (TApp t ty)

theorem bodyHit_app {arg : Term} {x k : Nat} {outs : List Typ} {t : Term} (u : Term)
    (h1 : ∀ a s, t ≠ Abs a s) :
    bodyHit arg x k outs (App t u) = (bodyHit arg x k outs t || bodyHit arg x k outs u) := by
  cases t with
  | Abs a s => exact absurd rfl (h1 a s)
  | _ => rfl

theorem bodyHit_tapp {arg : Term} {x k : Nat} {outs : List Typ} {t : Term} (ty : Typ)
    (h1 : ∀ a s, t ≠ TAbs a s) : bodyHit arg x k outs (TApp t ty) = bodyHit arg x k outs t := by
  cases t with
  | TAbs a s => exact absurd rfl (h1 a s)
  | _ => rfl

theorem bodyG_of_bodyHit {arg : Term} (body : Term) :
    ∀ {x k : Nat} {outs : List Typ}, bodyHit arg x k outs body = true →
      BodyG (pF arg) x k outs (pF body) := by
  induction body with
  | Var n =>
    intro x k outs h
    simp only [bodyHit, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, _⟩, h⟩ := h
    exact .var (argG_of_argHit arg h)
  | Abs ty t ih => intro x k outs h; rw [pF_abs]; exact .abs (ih h)
  | TAbs c t ih => intro x k outs h; rw [pF_tabs]; exact .tabs (ih h)
  | App t u iht ihu =>
    intro x k outs h
    by_cases hA : ∃ a s, t = Abs a s
    · obtain ⟨a, s, rfl⟩ := hA; simp [bodyHit] at h
    have h1 : ∀ a s, t ≠ Abs a s := fun a s e => hA ⟨a, s, e⟩
    rw [pF_app u h1]
    rw [bodyHit_app u h1, Bool.or_eq_true] at h
    rcases h with h | h
    · exact .appL (iht h)
    · exact .appR (ihu h)
  | TApp t ty iht =>
    intro x k outs h
    by_cases hA : ∃ a s, t = TAbs a s
    · obtain ⟨a, s, rfl⟩ := hA; simp [bodyHit] at h
    have h1 : ∀ a s, t ≠ TAbs a s := fun a s e => hA ⟨a, s, e⟩
    rw [pF_tapp ty h1]
    rw [bodyHit_tapp ty h1] at h
    exact .tappL (iht h)

/-! ## Environments and bound resolution -/

/-- `ty` resolves in `Γ` to the non-variable type `r` by following type-variable bounds, as
`promoteTVar` and `subCheck` do. -/
inductive Res (Γ : Env) : Typ → Typ → Prop
  | base {ty : Typ} : (∀ m, ty ≠ TVar m) → Res Γ ty ty
  | step {n : Nat} {ty r : Typ} : getBound Γ n = some ty → Res Γ ty r → Res Γ (TVar n) r

theorem Res.not_TVar {Γ : Env} {ty r : Typ} (h : Res Γ ty r) : ∀ m, r ≠ TVar m := by
  induction h with
  | base h => exact h
  | step _ _ ih => exact ih

theorem Res.promote {Γ : Env} {ty r : Typ} (h : Res Γ ty r) :
    ∀ {f r'}, promoteTVar f Γ ty = some r' → r' = r := by
  induction h with
  | @base ty hty =>
    intro f r' hp
    cases f with
    | zero => simp [promoteTVar] at hp
    | succ f =>
      cases ty with
      | TVar m => exact absurd rfl (hty m)
      | _ =>
        simp only [promoteTVar] at hp
        split at hp
        · simp at hp
        · exact (Option.some.inj hp).symm
  | step hb _ ih =>
    intro f r' hp
    cases f with
    | zero => simp [promoteTVar] at hp
    | succ f => simp only [promoteTVar, hb] at hp; exact ih hp

theorem Res.subCheck_all {Γ : Env} {ty d c : Typ} (h : Res Γ ty (Arr d c)) :
    ∀ {g X Y}, subCheck g Γ ty (All X Y) = false := by
  generalize hr : Arr d c = r at h
  induction h with
  | base _ => subst hr; intro g X Y; cases g <;> rfl
  | step hb _ ih =>
    intro g X Y
    cases g with
    | zero => rfl
    | succ g => simp [subCheck, hb, ih hr]

theorem getBound_EVar (Γ : Env) (ty : Typ) (n : Nat) : getBound (EVar Γ ty) n = getBound Γ n := rfl

theorem getBound_EBound_zero (Γ : Env) (c : Typ) : getBound (EBound Γ c) 0 = some (tshift 0 c) := by
  simp [getBound]

theorem getBound_EBound_succ (Γ : Env) (c : Typ) (n : Nat) :
    getBound (EBound Γ c) (n + 1) = (getBound Γ n).map (tshift 0) := by
  simp only [getBound, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  cases getBound Γ n <;> rfl

theorem getVar_EVar_zero (Γ : Env) (ty : Typ) : getVar (EVar Γ ty) 0 = some ty := rfl

theorem getVar_EVar_succ (Γ : Env) (ty : Typ) (n : Nat) :
    getVar (EVar Γ ty) (n + 1) = getVar Γ n := by
  simp [getVar]

theorem getVar_EBound (Γ : Env) (c : Typ) (n : Nat) :
    getVar (EBound Γ c) n = (getVar Γ n).map (tshift 0) := by
  simp only [getVar]; cases getVar Γ n <;> rfl

theorem Res.evar {Γ : Env} {ty r : Typ} (h : Res Γ ty r) (c : Typ) : Res (EVar Γ c) ty r := by
  induction h with
  | base h => exact .base h
  | step hb _ ih => exact .step (by rw [getBound_EVar]; exact hb) ih

theorem Res.ebound {Γ : Env} {ty r : Typ} (h : Res Γ ty r) (c : Typ) :
    Res (EBound Γ c) (tshift 0 ty) (tshift 0 r) := by
  induction h with
  | base h => exact .base (tshift_not_TVar h)
  | @step n ty r hb _ ih =>
    rw [tshift_zero_TVar]
    exact .step (by rw [getBound_EBound_succ, hb]; rfl) ih

/-! ## The use has no type -/

theorem getTyp_abs_none {f : Nat} {Γ : Env} {ty : Typ} {t : Term}
    (h : getTyp f (EVar Γ ty) t = none) : getTyp f Γ (Abs ty t) = none := by
  simp [getTyp, h]

theorem getTyp_tabs_none {f : Nat} {Γ : Env} {ty : Typ} {t : Term}
    (h : getTyp f (EBound Γ ty) t = none) : getTyp f Γ (TAbs ty t) = none := by
  simp [getTyp, h]

theorem getTyp_app_none_left {f : Nat} {Γ : Env} {t : Term} (u : Term)
    (h : getTyp f Γ t = none) : getTyp f Γ (App t u) = none := by
  simp [getTyp, h]

theorem getTyp_app_none_right {f : Nat} {Γ : Env} (t : Term) {u : Term}
    (h : getTyp f Γ u = none) : getTyp f Γ (App t u) = none := by
  simp only [getTyp, h]
  split
  · rfl
  · split <;> rfl

theorem getTyp_tapp_none {f : Nat} {Γ : Env} {t : Term} (ty : Typ)
    (h : getTyp f Γ t = none) : getTyp f Γ (TApp t ty) = none := by
  simp [getTyp, h]

theorem getTyp_abs_some {f : Nat} {Γ : Env} {a : Typ} {s : Term} {T : Typ}
    (h : getTyp f Γ (Abs a s) = some T) : ∃ T2, T = Arr a T2 := by
  simp only [getTyp] at h
  split at h
  · exact ⟨_, (Option.some.inj h).symm⟩
  · simp at h

theorem getTyp_tabs_some {f : Nat} {Γ : Env} {a : Typ} {s : Term} {T : Typ}
    (h : getTyp f Γ (TAbs a s) = some T) : ∃ T2, T = All a T2 := by
  simp only [getTyp] at h
  split at h
  · exact ⟨_, (Option.some.inj h).symm⟩
  · simp at h

/-! Subtyping between types whose head constructors rule it out. -/

theorem subCheck_arr_all (g : Nat) (Γ : Env) (a b c d : Typ) : subCheck g Γ (Arr a b) (All c d) = false := by
  cases g <;> rfl
theorem subCheck_arr_tvar (g : Nat) (Γ : Env) (a b : Typ) (n : Nat) : subCheck g Γ (Arr a b) (TVar n) = false := by
  cases g <;> rfl
theorem subCheck_all_arr (g : Nat) (Γ : Env) (a b c d : Typ) : subCheck g Γ (All a b) (Arr c d) = false := by
  cases g <;> rfl
theorem subCheck_all_tvar (g : Nat) (Γ : Env) (a b : Typ) (n : Nat) : subCheck g Γ (All a b) (TVar n) = false := by
  cases g <;> rfl
theorem subCheck_top_arr (g : Nat) (Γ : Env) (c d : Typ) : subCheck g Γ Top (Arr c d) = false := by
  cases g <;> rfl
theorem subCheck_top_all (g : Nat) (Γ : Env) (c d : Typ) : subCheck g Γ Top (All c d) = false := by
  cases g <;> rfl
theorem subCheck_top_tvar (g : Nat) (Γ : Env) (n : Nat) : subCheck g Γ Top (TVar n) = false := by
  cases g <;> rfl

theorem getTyp_var_some {f : Nat} {Γ : Env} {j : Nat} {T : Typ}
    (h : getTyp f Γ (Var j) = some T) : getVar Γ j = some T ∧ wfEnv Γ = true := by
  simp only [getTyp] at h
  split at h
  · next hw => exact ⟨h, hw⟩
  · cases h

theorem getTyp_app_inv {f : Nat} {Γ : Env} {t u : Term} {T : Typ}
    (h : getTyp f Γ (App t u) = some T) :
    ∃ ty1 a ty2, getTyp f Γ t = some ty1 ∧ promoteTVar f Γ ty1 = some (Arr a T) ∧
      getTyp f Γ u = some ty2 ∧ subCheck f Γ ty2 a = true := by
  simp only [getTyp] at h
  split at h
  · cases h
  · next ty1 h1 =>
    split at h
    · next a c h2 =>
      split at h
      · next ty2 h3 =>
        split at h
        · next hc => cases h; exact ⟨ty1, a, ty2, h1, h2, h3, hc⟩
        · cases h
      · cases h
    · cases h

theorem getTyp_tapp_inv {f : Nat} {Γ : Env} {t : Term} {ty2 T : Typ}
    (h : getTyp f Γ (TApp t ty2) = some T) :
    ∃ ty1 a c, getTyp f Γ t = some ty1 ∧ promoteTVar f Γ ty1 = some (All a c) ∧
      subCheck f Γ ty2 a = true := by
  simp only [getTyp] at h
  split at h
  · next ty1 h1 =>
    split at h
    · next a c h2 =>
      split at h
      · next hc => exact ⟨ty1, a, c, h1, h2, hc⟩
      · cases h
    · cases h
  · cases h

/-- A use blocked by the resolved bound of the variable's type has no type, at any fuel. -/
theorem UseG.getTyp_none {b : Typ} {j : Nat} {e : Term} (h : UseG b j e) :
    ∀ {Γ : Env} {ty r : Typ} {f : Nat}, SameShape b r → getVar Γ j = some ty → Res Γ ty r →
      getTyp f Γ e = none := by
  induction h with
  | @app j u hb =>
    intro Γ ty r f hs hv hres
    have hb' : blocksApp r j u = true := (hs.1 j u).symm.trans hb
    cases hT : getTyp f Γ (App (Var j) u) with
    | none => rfl
    | some T =>
      exfalso
      obtain ⟨ty1, a, ty2, h1, h2, h3, h4⟩ := getTyp_app_inv hT
      obtain ⟨hv1, hw⟩ := getTyp_var_some h1
      rw [hv] at hv1; cases hv1
      have := hres.promote h2; subst this
      cases u with
      | Abs a' s =>
        obtain ⟨T2, rfl⟩ := getTyp_abs_some h3
        cases a <;> simp [blocksApp] at hb'
        · rw [subCheck_arr_tvar] at h4; cases h4
        · rw [subCheck_arr_all] at h4; cases h4
      | TAbs a' s =>
        obtain ⟨T2, rfl⟩ := getTyp_tabs_some h3
        cases a <;> simp [blocksApp] at hb'
        · rw [subCheck_all_tvar] at h4; cases h4
        · rw [subCheck_all_arr] at h4; cases h4
      | Var n =>
        cases a <;> simp [blocksApp] at hb'
        subst hb'
        rw [h1] at h3; cases h3
        rw [hres.subCheck_all] at h4; cases h4
      | App _ _ => cases a <;> simp [blocksApp] at hb'
      | TApp _ _ => cases a <;> simp [blocksApp] at hb'
  | @tapp j T hb =>
    intro Γ ty r f hs hv hres
    have hb' : blocksTApp r T = true := (hs.2 T).symm.trans hb
    cases hT : getTyp f Γ (TApp (Var j) T) with
    | none => rfl
    | some T' =>
      exfalso
      obtain ⟨ty1, a, c, h1, h2, h4⟩ := getTyp_tapp_inv hT
      obtain ⟨hv1, hw⟩ := getTyp_var_some h1
      rw [hv] at hv1; cases hv1
      have := hres.promote h2; subst this
      cases T <;> cases a <;> simp [blocksTApp] at hb' <;>
        first
        | rw [subCheck_top_arr] at h4; cases h4
        | rw [subCheck_top_all] at h4; cases h4
        | rw [subCheck_top_tvar] at h4; cases h4
        | rw [subCheck_arr_all] at h4; cases h4
        | rw [subCheck_arr_tvar] at h4; cases h4
        | rw [subCheck_all_arr] at h4; cases h4
        | rw [subCheck_all_tvar] at h4; cases h4
  | @abs j a t _ ih =>
    intro Γ ty r f hs hv hres
    exact getTyp_abs_none (ih hs (by rw [getVar_EVar_succ]; exact hv) (hres.evar a))
  | @tabs j a t _ ih =>
    intro Γ ty r f hs hv hres
    exact getTyp_tabs_none (ih (hs.trans (SameShape.tshift 0 r).symm)
      (by rw [getVar_EBound, hv]; rfl) (hres.ebound a))
  | @appL j t u _ ih =>
    intro Γ ty r f hs hv hres; exact getTyp_app_none_left u (ih hs hv hres)
  | @appR j t u _ ih =>
    intro Γ ty r f hs hv hres; exact getTyp_app_none_right t (ih hs hv hres)
  | @tappL j t T _ ih =>
    intro Γ ty r f hs hv hres; exact getTyp_tapp_none T (ih hs hv hres)

/-! ## The argument has no type in the reduct's environment -/

/-- `Γ` agrees with `bs ++ outs` on the bounds `lookupB 0` reads. -/
def MatchB (Γ : Env) (outs bs : List Typ) : Prop :=
  ∀ i b, lookupB 0 outs bs i = some b → (∀ m, b ≠ TVar m) → ∃ r, Res Γ (TVar i) r ∧ SameShape b r

/-- `Γ` agrees with `outs` on the bounds `resolveBound` reads. -/
def MatchO (Γ : Env) (outs : List Typ) : Prop :=
  ∀ fuel i b, resolveBound fuel outs i = some b → ∃ r, Res Γ (TVar i) r ∧ SameShape b r

theorem lookupB_cons_zero (outs bs : List Typ) (c : Typ) : lookupB 0 outs (c :: bs) 0 = some c := by
  simp [lookupB]

theorem lookupB_cons_succ (outs bs : List Typ) (c : Typ) (i : Nat) :
    lookupB 0 outs (c :: bs) (i + 1) = lookupB 0 outs bs i := by
  unfold lookupB
  simp only [Nat.add_zero, List.length_cons, Nat.add_lt_add_iff_right, List.getElem?_cons_succ,
    Nat.add_sub_add_right]

theorem MatchB.evar {Γ : Env} {outs bs : List Typ} (h : MatchB Γ outs bs) (c : Typ) :
    MatchB (EVar Γ c) outs bs := by
  intro i b hl hb
  obtain ⟨r, hr, hs⟩ := h i b hl hb
  exact ⟨r, hr.evar c, hs⟩

theorem MatchB.ebound {Γ : Env} {outs bs : List Typ} (h : MatchB Γ outs bs) (c : Typ) :
    MatchB (EBound Γ c) outs (c :: bs) := by
  intro i b hl hb
  cases i with
  | zero =>
    rw [lookupB_cons_zero, Option.some.injEq] at hl; subst hl
    exact ⟨tshift 0 c, .step (getBound_EBound_zero Γ c) (.base (tshift_not_TVar hb)),
      (SameShape.tshift 0 c).symm⟩
  | succ i =>
    rw [lookupB_cons_succ] at hl
    obtain ⟨r, hr, hs⟩ := h i b hl hb
    have := hr.ebound c
    rw [tshift_zero_TVar] at this
    exact ⟨tshift 0 r, this, hs.trans (SameShape.tshift 0 r).symm⟩

theorem MatchO.matchB {Γ : Env} {outs : List Typ} (h : MatchO Γ outs) : MatchB Γ outs [] := by
  intro i b hl _
  simp only [lookupB, List.length_nil, Nat.add_zero, Nat.not_lt_zero, ↓reduceIte,
    Nat.sub_zero] at hl
  exact h _ i b hl

theorem MatchO.empty : MatchO .Empty [] := by
  intro fuel i b h
  cases fuel <;> simp [resolveBound] at h

theorem MatchO.evar {Γ : Env} {outs : List Typ} (h : MatchO Γ outs) (c : Typ) :
    MatchO (EVar Γ c) outs := by
  intro fuel i b hl
  obtain ⟨r, hr, hs⟩ := h fuel i b hl
  exact ⟨r, hr.evar c, hs⟩

theorem resolveBound_cons_succ (fuel : Nat) (c : Typ) (outs : List Typ) (i : Nat) :
    resolveBound fuel (c :: outs) (i + 1) = resolveBound fuel outs i := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [resolveBound, List.getElem?_cons_succ, List.drop_succ_cons]

theorem MatchO.ebound {Γ : Env} {outs : List Typ} (h : MatchO Γ outs) (c : Typ) :
    MatchO (EBound Γ c) (c :: outs) := by
  intro fuel i b hl
  cases i with
  | zero =>
    cases fuel with
    | zero => simp [resolveBound] at hl
    | succ fuel =>
      cases c with
      | TVar m =>
        simp only [resolveBound, List.getElem?_cons_zero, List.drop_succ_cons, List.drop_zero] at hl
        obtain ⟨r, hr, hs⟩ := h fuel m b hl
        have := hr.ebound (TVar m)
        exact ⟨tshift 0 r, .step (getBound_EBound_zero Γ (TVar m)) this,
          hs.trans (SameShape.tshift 0 r).symm⟩
      | _ =>
        simp only [resolveBound, List.getElem?_cons_zero, Option.some.injEq] at hl
        subst hl
        exact ⟨_, .step (getBound_EBound_zero Γ _) (.base (tshift_not_TVar (by intro m hm; cases hm))),
          (SameShape.tshift 0 _).symm⟩
  | succ i =>
    rw [resolveBound_cons_succ] at hl
    obtain ⟨r, hr, hs⟩ := h fuel i b hl
    have := hr.ebound c
    rw [tshift_zero_TVar] at this
    exact ⟨tshift 0 r, this, hs.trans (SameShape.tshift 0 r).symm⟩

/-- An argument with a hit at `k = 0` has no type. -/
theorem ArgG.getTyp_none {outs bs : List Typ} {A : Term} (h : ArgG 0 outs bs A) :
    ∀ {Γ : Env} {f : Nat}, MatchB Γ outs bs → getTyp f Γ A = none := by
  induction h with
  | @hit bs i e b hl hu =>
    intro Γ f hm
    obtain ⟨r, hr, hs⟩ := hm i b hl hu.not_TVar
    exact getTyp_abs_none (hu.getTyp_none hs (getVar_EVar_zero Γ (TVar i)) (hr.evar (TVar i)))
  | @abs bs ty e _ ih => intro Γ f hm; exact getTyp_abs_none (ih (hm.evar ty))
  | @tabs bs c t _ ih => intro Γ f hm; exact getTyp_tabs_none (ih (hm.ebound c))
  | @appL bs t u _ ih => intro Γ f hm; exact getTyp_app_none_left u (ih hm)
  | @appR bs t u _ ih => intro Γ f hm; exact getTyp_app_none_right t (ih hm)
  | @tappL bs t ty _ ih => intro Γ f hm; exact getTyp_tapp_none ty (ih hm)

/-! ## The substituted body has no type -/

theorem subst_var_self (x : Nat) (A : Term) : subst (Var x) x A = A := by
  simp [subst]

/-- `subst body x A` has no type when `A` is the argument pushed under the body's binders so far:
`k` type binders, each adding one `shiftTyp 0` (the invariant `hinv`). -/
theorem BodyG.getTyp_none {arg : Term} {x k : Nat} {outs : List Typ} {body : Term}
    (h : BodyG arg x k outs body) :
    ∀ {Γ : Env} {A : Term} {f : Nat}, MatchO Γ outs →
      (∀ d outs', ArgG (k + d) outs' [] arg → ArgG d outs' [] A) →
      getTyp f Γ (subst body x A) = none := by
  induction h with
  | @var x k outs ha =>
    intro Γ A f hm hinv
    rw [subst_var_self]
    exact (hinv 0 outs ha).getTyp_none hm.matchB
  | @abs x k outs ty t _ ih =>
    intro Γ A f hm hinv
    simp only [subst]
    rw [Nat.add_comm 1 x]
    refine getTyp_abs_none (ih (hm.evar ty) ?_)
    intro d outs' ha
    exact (hinv d outs' ha).under_shift (c := 0)
  | @tabs x k outs c t _ ih =>
    intro Γ A f hm hinv
    simp only [subst]
    refine getTyp_tabs_none (ih (hm.ebound c) ?_)
    intro d outs' ha
    rw [show k + 1 + d = k + (d + 1) by omega] at ha
    exact (hinv (d + 1) outs' ha).under_shiftTyp (bs' := []) trivial
  | @appL x k outs t u _ ih =>
    intro Γ A f hm hinv; simp only [subst]; exact getTyp_app_none_left _ (ih hm hinv)
  | @appR x k outs t u _ ih =>
    intro Γ A f hm hinv; simp only [subst]; exact getTyp_app_none_right _ (ih hm hinv)
  | @tappL x k outs t ty _ ih =>
    intro Γ A f hm hinv; simp only [subst]; exact getTyp_tapp_none ty (ih hm hinv)

/-! ## The reduct has no type -/

theorem hasHitRedex_app {ctx : List Typ} {t : Term} (u : Term) (h1 : ∀ a s, t ≠ Abs a s) :
    hasHitRedex ctx (App t u) = (hasHitRedex ctx t || hasHitRedex ctx u) := by
  cases t with
  | Abs a s => exact absurd rfl (h1 a s)
  | _ => rfl

theorem hasHitRedex_tapp {ctx : List Typ} {t : Term} (ty : Typ) (h1 : ∀ a s, t ≠ TAbs a s) :
    hasHitRedex ctx (TApp t ty) = hasHitRedex ctx t := by
  cases t with
  | TAbs a s => exact absurd rfl (h1 a s)
  | _ => rfl

/-- A term with a hit redex steps, and its reduct has no type (at any fuel). -/
theorem hasHitRedex_reduct (t : Term) :
    ∀ {ctx : List Typ} {Γ : Env} {f : Nat}, hasHitRedex ctx t = true → MatchO Γ ctx →
      ∃ t', pstep t = some t' ∧ getTyp f Γ t' = none := by
  induction t with
  | Var n => intro ctx Γ f h; simp [hasHitRedex] at h
  | Abs ty t ih =>
    intro ctx Γ f h hm
    obtain ⟨t', hst, hty⟩ := ih (f := f) h (hm.evar ty)
    exact ⟨Abs ty t', by rw [pstep.eq_1, hst]; rfl, getTyp_abs_none hty⟩
  | TAbs c t ih =>
    intro ctx Γ f h hm
    obtain ⟨t', hst, hty⟩ := ih (f := f) h (hm.ebound c)
    exact ⟨TAbs c t', by rw [pstep.eq_4, hst]; rfl, getTyp_tabs_none hty⟩
  | App t u iht ihu =>
    intro ctx Γ f h hm
    by_cases hA : ∃ a s, t = Abs a s
    · obtain ⟨a, body, rfl⟩ := hA
      have hb : bodyHit u 0 0 ctx body = true := h
      refine ⟨subst (pF body) 0 (pF u), rfl, ?_⟩
      exact (bodyG_of_bodyHit body hb).getTyp_none hm (fun d outs' ha => by
        rw [Nat.zero_add] at ha; exact ha)
    have h1 : ∀ a s, t ≠ Abs a s := fun a s e => hA ⟨a, s, e⟩
    rw [hasHitRedex_app u h1, Bool.or_eq_true] at h
    rw [pstep.eq_3 _ _ (fun a b hab => h1 a b hab)]
    rcases h with h | h
    · obtain ⟨t', hst, hty⟩ := iht (f := f) h hm
      rw [hst]
      exact ⟨_, rfl, getTyp_app_none_left _ hty⟩
    · obtain ⟨u', hst, hty⟩ := ihu (f := f) h hm
      rw [hst]
      cases pstep t <;> exact ⟨_, rfl, getTyp_app_none_right _ hty⟩
  | TApp t ty iht =>
    intro ctx Γ f h hm
    by_cases hA : ∃ a s, t = TAbs a s
    · obtain ⟨a, s, rfl⟩ := hA; simp [hasHitRedex] at h
    have h1 : ∀ a s, t ≠ TAbs a s := fun a s e => hA ⟨a, s, e⟩
    rw [hasHitRedex_tapp ty h1] at h
    obtain ⟨t', hst, hty⟩ := iht (f := f) h hm
    exact ⟨TApp t' ty, by rw [pstep.eq_6 _ _ (fun a b hab => h1 a b hab), hst]; rfl,
      getTyp_tapp_none ty hty⟩

/-- **BS**: on every valid member the reduct has no type, so `typeCheck` fails and `P` is
`some false`. -/
theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro x hv hm hP
  obtain ⟨t', hst, hty⟩ := hasHitRedex_reduct x.t (f := 1000) hm MatchO.empty
  unfold Valid at hv
  unfold P Etna.Holds SpecSb_shift_typ_tabs_no_incr.prop_SinglePreserve at hP
  cases hg : getTyp 40 .Empty x.t with
  | none => rw [hg] at hv; cases hv
  | some ty =>
    apply hP
    simp [hg, hst, SpecLibSb_shift_typ_tabs_no_incr.mtypeCheck, typeCheck, hty]

end SystemF.Claims.shift_typ_tabs_no_incr.BS
