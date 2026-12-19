# SystemF/subst_typ_tabs_no_shift claims

b: the input is a chain of `Abs`/`TAbs` binders (the outer spine) ending in a type β-redex
`TApp (TAbs B body) ty` where `ty` has a free type variable (bound by the outer spine). `body` is
itself a binder chain (the body spine) ending in a leaf. The redex variable X occurs *deeply*, i.e.
under at least one `TAbs` of the body spine, at a place that shows up in the term's type, with a
comparison direction that no bound can rescue. There are three such places: (1) a body-spine
`Abs` annotation or `TAbs` bound below a body `TAbs` contains X. Polarity is tracked, and a free
variable of `ty` ends up either where the correct index is on the left of `<:` (always rejected), or
where the wrong index is on the left and names a spine binder with a non-variable bound. (2) The
leaf is `Var i`, bound by a body-spine `Abs` whose annotation mentions X deeply. (3) The leaf is
`TApp (Var f) arg`, with `f : TVar m` naming a spine `TAbs` bounded by `All bnd res`. Either
`res = TVar 0` and X occurs rejected in `arg`, or that `TAbs` heads the body spine with
`bnd = X`, `arg = X`, and a free variable of `ty` is rejected covariantly.
uses checker: no (`member` only walks the input's syntax and its binder lists).

mutation touches: **step only**. The mutation is in the `TAbs` clause of `substTyp`:
`substTyp t2 (1 + x) ty` instead of `substTyp t2 (1 + x) (tshift 0 ty)`. `pstep` calls `substTyp` at
type β-redexes. The checker (`tshift`, `tsubst`, `getVar`, `getBound`, `wf*`, `promoteTVar`,
`subCheck`, `getTyp`, `typeCheck`) never calls `substTyp`, so it is the base checker
(`Bridge.getTyp_eq`, `Bridge.typeCheck_eq`, …).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (proof `BS.bug_soundness`) | The reduct's check fails at **every** fuel, so fuel plays no part. `outer_rej` walks the outer spine, which `pstep` and both types keep. `body_rej` follows `bodyHit` down the body spine with the invariant `BodyInv`. That invariant links b's lists `tbs`/`vbs` to three environments: `Ein` (types the input; it still has X), `Er` (types the reduct: outer binders plus buggily substituted body binders) and `Es` (the final `subCheck`'s, with the input type's correct bounds). At depth n the reduct carries `tsubst a n ty` and the input type `tsubst a n (shiftBy n 0 ty)`. `occRejected_rej` / `freeRejected_rej` give the rejection. A correct index on the left fails in any environment, since `getBound e c` has free variables > c (`subCheck_tvar_false`). A wrong index on the left fails if its binder's bound is a non-variable (`EnvGood`). Each rule then ends in a failing comparison. Rule (1) fails at the annotation (pos = true). Rule (2) fails at the leaf: the annotation's other occurrence, `shiftBy` commuted through `tsubst` (`shiftBy_tsubst`, `occRejected_shiftBy`), at the other polarity (`typMentions_polar`). Rule (3a) fails at the leaf's result type `arg`. In rule (3b) the reduct is untypeable, because its argument check `ty <: shiftBy n 0 ty` fails in `Er`. Non-vacuous: `memberExample_facts`. |
| FC as written | REFUTED (fuel) | `fc_refuted` (`fcWitnessN 999`) | `λ_:deepArr 999. ΛY<:Top. (ΛX<:Top. ΛZ<:Top. λz:X. z) [Y]` is valid and a member, and `SpecSf.prop_SinglePreserve = some false` (`decide`, `maxRecDepth 200000`). `getTyp 40` never compares the outer annotation, but `subCheck 1000` of the reduct's `Arr (deepArr 999) _` against the input type runs out of fuel. `fcWitness_998_Pf`: at 998 it is still a member and Pf holds, so the failure is fuel only. b does not exclude fuel failures, because outer-spine `Abs` annotations are unconstrained. |
| FC modulo fuel | RESTRICTED | `fc_mod_fuel` | `Lib.pstep_preserves_mod_fuel 40` applied directly (Sf is Impl). It holds for every input, so b plays no role. |
| FC under a fuel hypothesis (optional) | RESTRICTED | `fc_under_fuel_stability` | Hypothesis: the base checker's verdict on the reduct is the same at every fuel `n ≥ 1000` (`typeCheckN n = typeCheckN 1000`), i.e. fuel 1000 is enough. It follows from `Lib.pstep_preserves_mod_fuel` and b plays no role. Without the hypothesis it is REFUTED (`fc_refuted`). |
| FS-step | REFUTED | `fs_step_refuted` (`fsWitness`) | `λa:Top. ΛY<:Top. (ΛX<:Top. ΛZ<:X. λb:(X→Top). a) [Y]` (7 nodes) is valid and not a member: X is at a negative position whose wrong index names `Z`, which has a variable bound. Sb steps to `…λb:(Z→Top)…` and Sf to `…λb:(Y→Top)…`. P still holds (`fsWitness_P`), so this is a collateral change. An `#eval` scratch search over 6 annotation types (`Top`, `TVar 0`, `TVar 1`, `TVar 1→Top`, `Top→TVar 1`, `∀Top.Top`; term variables 0/1) found no valid non-member with a changed step at ≤ 6 nodes. Not trivial: this is the conjunct the mutation touches. |
| FS-checker | PROVED (**trivial**) | `fs_checker` (`FS.fs_checker`, from `Bridge.getTyp_eq`) | Holds for **every** input, valid or not, member or not, because the checker never calls `substTyp`. It is not evidence about b. |
| FS (conjunction) | REFUTED | `fs_refuted` | Through FS-step, with the same `fsWitness`. |
| FS quantified | RESTRICTED (one-sided, pure syntactic condition, plus factoring) | `fs_restricted`, `FS.pstep_eq_of_tyRedexesSafe`, `FS.P_factor`, `P_iff_Pf_of_tyRedexesSafe`, `member_not_tyRedexesSafe`, `inexactWitness_facts`, `fsWitness_not_safe`, `gapWitness_facts`, `gapWitness2_facts` | See below. |

**FS quantified.**
- **r = `FS.tyRedexesSafe`**: every type β-redex `TApp (TAbs _ body) ty` of the input has a closed
  `ty` (`typHasFree 0 ty = false`, so `tshift 0 ty = ty`) or a `TAbs`-free `body` (the base step
  keeps it `TAbs`-free, `noTAbs_pstep`). It is a pure input condition, with no simulation.
- **r ⇒ Sb x = Sf x** on the whole pair, for every input (Valid and ¬b not needed):
  `fs_of_tyRedexesSafe` / `fs_restricted`.
- **Factoring** (`FS.P_factor`): P is SinglePreserve with the *base* checker applied to `Sb.pstep`,
  because `Sb.getTyp = Sf.getTyp` and `Sb.typeCheck = Sf.typeCheck`. So P reads the buggy code only
  through the step, and there are **no reduct-side checker differences**. Hence r ⇒ (P ↔ Pf)
  (`P_iff_Pf_of_tyRedexesSafe`).
- **Footprint vs b**: b ⊆ ¬r (`member_not_tyRedexesSafe`, via `FS.bodyHit_facts`: every rule needs
  `deep`, i.e. a body `TAbs`, and a free variable of `ty`).
- **r is not exact**: `inexactWitness = ΛY. (ΛX. ΛZ. λz:Top. z) [Y]` is in ¬r ∖ b, yet the steps
  agree, because X does not occur.
- **¬r ∖ b with a changed step** holds both kinds:
  - *collateral change*: `fsWitness` (step changed, P holds);
  - *predicate incompleteness*: `gapWitness` (OUTCOME.md gap (a), the buggy redex inside an outer
    type β-redex, 7 nodes) and `gapWitness2` (`ΛY. (ΛX. ΛZ. λz:X. z) [Y] [Top]`, 7 nodes, the redex
    under a further `TApp`, which b's spine does not enter). In both, ¬P and Pf hold.
- **No exact footprint is claimed.** Whether the changed clause changes the result depends on the
  *stepped* body (inner redexes can create or erase occurrences of X under a `TAbs`). An exact
  condition would replay `pstep`/`substTyp`, i.e. a control-flow footprint, and none is given. b is
  not claimed complete.

effort (lines including comments and blank lines; non-blank lines in parentheses):
- **BS: 1064 (976)** (`BS.lean`). The parts: header 35; `shiftBy` and its commutation with `tshift` /
  `tsubst` 70; `fvGe` / `getBound` chain / `subCheck_tvar_false` 106; `Rej` and the two rejection
  lemmas 155; polarity bookkeeping (`typHasFree_polar`, `typMentions_polar`, `occRejected_shiftBy`)
  109; binder facts (`isAll0`, `namedIdx`, `inIdx`) 62; checker inversion 72; `pstep` on spines 13;
  body spine (`BodyInv`, its two push lemmas, `body_rej`) 288; outer spine (`OuterInv`, `outer_rej`)
  130; final 24. There is also a 2-line restatement and the non-vacuity example in `Claims.lean`.
- **FS (+ quantification): about 455** (`FS.lean` 360, plus about 95 in `Claims.lean`: witnesses
  and restatements). The parts: FS-checker and factoring 31; buggy = base `substTyp` on closed
  arguments or `TAbs`-free bodies, and `noTAbs` preservation by the base step, 124; the condition and
  `pstep_eq_of_tyRedexesSafe` 61; b ⊆ ¬r 119.
- **Bridge: 159** (`Bridge.lean`: Sb's `tshift`, `tsubst`, `shift`, `shiftTyp`, `subst`,
  `fromMaybe`, `getVar`, `getBound`, `wfTyp`, `wfEnv`, `promoteTVar`, `subCheck`, `getTyp`,
  `typeCheck` are equal to Impl's). The Sf/Impl bridge is 0 lines (Sf exports Impl). Only FS uses
  the bridge.
- FC: about 50 lines in `Claims.lean`. `Axioms.lean`: 23.

BS/FS uses Lib?
- BS: **no**. It uses only the buggy code's definitions and its own lemmas (no bridge either).
- FS: no Lib metatheory, only the `pstep` equation lemmas `Lib.pstep_abs_some`,
  `Lib.pstep_app_some` and `Lib.pstep_tapp_some` (in `FS.noTAbs_pstep`).
- FC: `Lib.pstep_preserves_mod_fuel`, `Lib.typeCheckN`, `Lib.typeCheck_eq_typeCheckN` and
  `Lib.FuelCounterexample.deepArr`.

axioms (`lake lean EtnaLean/SystemF/Claims/subst_typ_tabs_no_shift/Axioms.lean`):
```
'SystemF.Claims.subst_typ_tabs_no_shift.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.subst_typ_tabs_no_shift.memberExample_facts' depends on axioms: [propext]
'SystemF.Claims.subst_typ_tabs_no_shift.fc_refuted' depends on axioms: [propext]
'SystemF.Claims.subst_typ_tabs_no_shift.fcWitness_998_Pf' depends on axioms: [propext]
'SystemF.Claims.subst_typ_tabs_no_shift.fc_mod_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.subst_typ_tabs_no_shift.fc_under_fuel_stability' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.subst_typ_tabs_no_shift.fs_checker' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.subst_typ_tabs_no_shift.fs_step_refuted' depends on axioms: [propext]
'SystemF.Claims.subst_typ_tabs_no_shift.fs_refuted' depends on axioms: [propext]
'SystemF.Claims.subst_typ_tabs_no_shift.fsWitness_P' depends on axioms: [propext]
'SystemF.Claims.subst_typ_tabs_no_shift.fs_restricted' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.subst_typ_tabs_no_shift.member_not_tyRedexesSafe' depends on axioms: [propext]
'SystemF.Claims.subst_typ_tabs_no_shift.P_iff_Pf_of_tyRedexesSafe' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.subst_typ_tabs_no_shift.FS.P_factor' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.subst_typ_tabs_no_shift.inexactWitness_facts' depends on axioms: [propext]
'SystemF.Claims.subst_typ_tabs_no_shift.fsWitness_not_safe' depends on axioms: [propext]
'SystemF.Claims.subst_typ_tabs_no_shift.gapWitness_facts' depends on axioms: [propext]
'SystemF.Claims.subst_typ_tabs_no_shift.gapWitness2_facts' depends on axioms: [propext]
```

what was hard:
- **Stating the rejection compositionally.** The trick is to compare the two substitutions as
  `tsubst A n (shiftBy (mb+d) 0 ty)` (correct) against `tsubst A n (shiftBy mb 0 ty)` (buggy). The
  orientation is a Bool (`Rej pos`), flipped at `Arr`-left and `All`-bound exactly as b's
  `pos`. The environment condition `EnvGood` is shifted by the binders inside the compared types.
  Then b's `freeRejected` / `occRejected` turn into two short inductions.
- **Rule (2)** looked like it needed antisymmetry of subtyping plus weakening (the annotation
  appears both contravariantly and covariantly). It does not. Some free variable of `ty` sits at a
  definite polarity inside a definite occurrence of X, so one of the two comparisons has the
  correct index on the left and fails in any environment. The second comparison is under a
  `getVar` shift, which is commuted into the template (`shiftBy_tsubst`, `occRejected_shiftBy`).
- **Index bookkeeping for rule (3)** (the OUTCOME's item (v)). b's `namedTBinder` indexes `tbs`,
  which omits X, while the input's environment still has X between the body and the outer binders.
  `namedIdx` (`namedTBinder = namedIdx.bind (tbs[·]?)`) and `inIdx n j` (+1 past the `n` body
  binders) relate the two. `BodyInv` carries what rule 3 needs: `getVar` of each `TVar`-annotated
  binder, the shape `All _ (TVar 0)` of the named bounds in `Er` and `Ein`, and, for rule (3b), the
  exact bound `All (shiftBy n 0 ty) _` of the binder heading the body spine. Each push lemma is
  routine once the invariant is right.
- None of the predicted Lib metatheory (relating `tsubst` under `All` to `substTyp` under `TAbs`,
  bound-chain monotonicity) was hard. The checker's `tsubst` and the buggy `substTyp` map the spine
  binders the same way, up to the `shiftBy` of `ty`. The leaf's type never needs to be computed
  except in rule (3). Bound-chain monotonicity is the 30-line `getBound_fvGe`.
- FS has no clean exact footprint. The changed clause's effect depends on the stepped body, so the
  pure condition `tyRedexesSafe` is one-sided.
