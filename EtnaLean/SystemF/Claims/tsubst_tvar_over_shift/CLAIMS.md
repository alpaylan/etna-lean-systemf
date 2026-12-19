# SystemF/tsubst_tvar_over_shift claims
b: the closed term is a chain of λ/Λ binders around a single type redex `(Λ<:B. body) [A]` whose body has no redex, and one of two families holds. An *inner reference* at level x is a `TVar y` with 1 ≤ y < x, i.e. a type variable bound inside the body other than the innermost binder. (1) The checker's instantiation goes wrong. The body has no type application, its annotations and bounds have no inner reference, and its applications cannot promote through the redex binder: there is no application, or the binder is unused, or B is `Top`/a `∀`, or A = B. The body's type U (from `getTyp 40` on the body) has a *witnessed* inner reference: a positive one, or a negative one where binder y−1 has a non-variable bound. (2) The reduction rewrites a type argument. The body contains `x_k [TVar y]` with y an inner reference and binder y−1 bounded by a non-variable. `x_k` has a clean annotation, and its type is `∀<:TVar z._` or a type variable with a clean bound of that shape, with z bound in the body and z ≠ y−1.
uses checker: yes. b calls the buggy `getTyp 40` on the redex body (env `EBound(walked prefix, B)`) and on body variables `Var k` (walked env), and the buggy `getBound` on the walked env. It never calls them on substituted or shifted terms.

mutation touches: both. Only `tsubst` changes: in its `TVar` case, `y < x` gives `TVar (y-1)` instead of `TVar y`, so the two disagree exactly on `1 ≤ y < x`. The step reaches `tsubst` through `substTyp` at a `TApp (TAbs _ _) _` redex of `pstep`. The checker reaches it through `getTyp`'s `TApp` rule, on the input (`getTyp 40`) and on the reduct (`typeCheck`). `tshift`, `shift`, `shiftTyp`, `subst`, `fromMaybe`, `getBound`, `getVar`, `wfTyp`, `wfEnv`, `subCheck` and `promoteTVar` are unchanged (`Bridge.lean`).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `claim_BS` (`bs`, BS.lean) | See "BS proof" below. Fuel only helps here: every way the reduct's check can fail (including fuel) gives ¬P. |
| FC as written | REFUTED (fuel) | `claim_FC_as_written_refuted` (`fc_as_written_refuted`, FC.lean, `decide`) | Witness `fcWitness 997` = `(ΛX.ΛY.λx:Y.λy:deepArr 997.ΛZ.x)[Top]`. This is the family-1 member `(ΛX.ΛY.λx:Y.ΛZ.x)[Top]` with a deep annotation grafted in (body type `∀Y. Y → deepArr → ∀Z.TVar 1`, a positive inner reference). Sf types and steps it correctly, but the final `subCheck 1000` of `typeCheck` runs out of fuel. `fcWitness 996` is a member and satisfies Pf (`fcWitness_996_Pf`), so this is a fuel failure only. |
| FC modulo fuel | RESTRICTED | `claim_FC_mod_fuel` (`fc_mod_fuel`) | One line from `Lib.pstep_preserves_mod_fuel 40` (Sf is Impl). It holds for every input: `Valid` and `member` are unused, so b plays no role. |
| FC under a fuel hypothesis (optional) | RESTRICTED | `claim_FC_under_fuel` (`fc_under_fuel`) | Hypothesis `FuelSuffices x`: whenever Sf's reduct check succeeds at all large fuels, it succeeds at fuel 1000. `fcWitness 997` violates exactly this. The proof is `Lib.pstep_preserves_mod_fuel` again, and b plays no role. Without the hypothesis the claim is REFUTED (row above). |
| FS-step | REFUTED | `claim_FS_step_refuted` (`fs_step_refuted`, `decide`) | `fsWitness` = `(ΛX.λx:(∀A.∀B.A).x)[Top]` (4 nodes, the smallest shape with a type redex). It is Valid and not a member, because its annotation has an inner reference (`A` = `TVar 1` at level 2). Sb steps to `λx:(∀A.∀B.B).x`, Sf to `λx:(∀A.∀B.A).x`. Not trivial: the step calls `tsubst`. |
| FS-checker | REFUTED | `claim_FS_checker_refuted` (`fs_checker_refuted`, `decide`) | Same witness: Sb types it at `(∀A.∀B.B)→(∀A.∀B.B)`, Sf at the annotation's own type. Not trivial: `getTyp`'s `TApp` rule calls `tsubst`. `fsCheckerOnly` = `λf:(∀X.∀A.∀B.A). f [Top]` (3 nodes, no redex) refutes FS-checker on an input where FS-step holds (`fsCheckerOnly_facts`). |
| FS (conjunction) | REFUTED | `claim_FS_refuted` (`fs_refuted`) | Witness `fsWitness`. |
| FS quantified | sufficient pure footprint PROVED, with factoring; exact footprint not found | `claim_FS_of_noTApp`, `claim_P_iff_Pf_of_noTApp`, `claim_noTApp_not_exact`, `claim_member_hasTApp`, `missWitness_facts`, `fsWitness_P`, `reductCheckerDiff_facts` | See "FS quantification" below. |

## BS proof

`prefix_breaks` carries the λ/Λ prefix through. The step contracts only the one redex, since the body is redex-free (`pstep_redexFree`). The input's and the reduct's types share the prefix's binders, and `Sub` between them inverts (`Lib.Sub.arr_arr_inv`/`all_all_inv`) to `Sub` between the redex's type and the reduct's type in *some* environment. So it suffices that no environment relates those two types.

- **Family 1** (`family1`).
  - The buggy checker types the redex at `Sb.tsubst U 0 A` (`getTyp_redex`). The body has no `TApp`, so its `U` is the base checker's (`getTyp_noTApp`).
  - The annotations are clean, so the reduct is `Impl.substTyp body 0 A` (`substTyp_clean`, via `tsubst_clean`). It has no `TApp`, so Sb's `typeCheck` is the base checker on it.
  - **Exact substitution** (`typed_substB_exact`, Exact.lean) types the reduct at exactly `Impl.tsubst U 0 A`. `Lib.Typed.substB` only gives a subtype. The exact version needs promotion chains to commute with substitution, which is what the four alternatives of `instantiationBreaks` provide (`Mode1`):
    - no application;
    - binder unused: no type in any chain mentions it (`EnvAvoids`, `typed_avoids`, `promote_substB_avoid`);
    - B is `Top`/`∀`: a chain through the binder never ends in an arrow (`promote_substB_hit`);
    - A = B: the chain continues identically (`promote_substB_hit`).
  - `typed_det` pins down the reduct's type.
  - `not_sub_witnessed` (Witnessed.lean) shows `Impl.tsubst U k P` is never `<:` `Sb.tsubst U k P`, by induction along the witnessed path. At a positive `TVar y` the goal is `TVar y <: TVar (y-1)`, which fails because bound chains only go outward (`getBound_freeGe`, `not_sub_tvar_of_lt`). At a negative one the goal is `TVar (y-1) <: TVar y`, which fails because binder y−1's bound is not a variable (`not_sub_tvar_of_bound`, with `BoundsShape` tracking non-variable bounds under the `∀`s).
- **Family 2** (`typeArgBreaks_none`, Family2.lean). `BodyEnv` relates the input's environment inside the body to the reduct's, i.e. the body's binders substituted by the buggy `tsubst`. Where b recorded an annotation or bound as clean, the reduct's variable types and bounds are the correct substitution of the input's (`BodyEnv.getVar`, `BodyEnv.getBound_clean`). Non-variable bounds stay non-variable (`BodyEnv.getBound_nonVar`). At `x_k [TVar y]` the reduct has `x_k [TVar (y-1)]`, the head still promotes to `∀<:TVar z._`, and `TVar (y-1) <: TVar z` fails (`not_sub_tvar_of_bound`). Typing is strict, so the buggy `getTyp` is `none` on the reduct at every fuel (`badTypeArg_none`).

## FS quantification

**Footprint r = `noTApp x.t`** (no `TApp` node). This is a pure input condition, not a control-flow footprint.
- `fs_of_noTApp`: if `noTApp x.t` then `Sb x = Sf x`, i.e. the same step and the same input type. No `Valid` is needed.
- Factoring, including the reduct-side checker: under r the reduct has no `TApp` either (`pstep_noTApp`, which needs `noTApp_subst`), so the two `typeCheck`s agree on it. Hence `prop_SinglePreserve` is identical (`prop_eq_of_noTApp`) and `P x ↔ Pf x` (`P_iff_Pf_of_noTApp`).
- **b ⊆ ¬r** (`member_hasTApp`): every member has a type redex.
- r is not exact: `(ΛX.λx:X.x)[Top]` has a `TApp`, yet the pair agrees (`noTApp_not_exact`). The buggy `tsubst` agrees with the base one except on `TVar y` with `1 ≤ y < cutoff`.
- An exact footprint was not found. The checker substitutes into types it computed itself (`getVar` shifts, earlier instantiations; that is how family 1 gets an inner reference from clean annotations). The step substitutes into the already-stepped body. So an exact condition would replay `getTyp`/`pstep`, i.e. it would be a control-flow footprint. None is claimed.
- `¬r ∖ b` splits into:
  - collateral change: `fsWitness`. Sb ≠ Sf on both conjuncts, but P holds (`fsWitness_P`), because the step and the checker err consistently.
  - predicate incompleteness: `missWitness`, the blind report's group-(a) miss `(ΛX.ΛY<:X.λx:(∀A<:X.Y).ΛZ<:(X→Y).x)[Top]`. It is Valid, not a member, and ¬P (`missWitness_facts`).
  - unchanged: `noTApp_not_exact`'s witness.
  - **reduct-side checker difference**, masked by the verdict: `reductCheckerDiff` = `(λg:Top.g)(λf:(∀X.∀A.∀B.A). f [Top])`. The input pair agrees and both step to `fsCheckerOnly`, but `Sb.getTyp 1000` and `Sf.getTyp 1000` give different types on that reduct; P and Pf both hold (`reductCheckerDiff_facts`). Under r there is no reduct-side difference (factoring lemma).
- No completeness of b is claimed.

effort (non-blank lines):
- BS: 851 in total.
  - Agree.lean: 99. `tsubst_clean`, `substTyp_clean`, `getTyp_noTApp`, `pstep_redexFree`; `getTyp_noTApp` is reused by FS.
  - Witnessed.lean: 190 (`freeGe`, `not_sub_witnessed`).
  - Exact.lean: 250 (avoidance, exact promotion/substitution, determinism).
  - Family2.lean: 230 (`BodyEnv`, `badTypeArg_none`).
  - BS.lean: 132 (inversions, `family1`, `prefix_breaks`, `bs`).
- FS (+ quantification): 192 (FS.lean). Witnesses about 50; footprint, factoring and b ⊆ ¬r about 140.
- FC: 53.
- Claims.lean: 46 (restatements).
- Bridge: 0 lines for Sf/Impl (Sf exports Impl). The unchanged-helper bridge Sb ↔ Impl is 73 lines (Bridge.lean: `tshift_eq` … `promoteTVar_eq`), used by BS and FS.

BS/FS uses Lib?
- BS: yes, substantively.
  - Relations: `Lib.Sub`/`Promote`/`Typed`, with `sub_of_subCheck`, `promote_of_promoteTVar`, `typed_of_getTyp`.
  - From Subst.lean: `Lib.SubstB` with `getVar`, `getBound_ne`, `wfEnv_of`, `wfTyp`, and **`Lib.Sub.substB`**, the subtyping substitution lemma, which rests on transitivity/narrowing (SubTrans).
  - Inversions: `Lib.Sub.arr_arr_inv`/`all_all_inv`, `Lib.Promote.all_eq` (Preserve).
  - Syntax lemmas: `tsubst_tshift_cancel`, `tsubst_tshift_zero`, `tshift_*`, and the getVar/getBound equation lemmas.
  - Not used: preservation, or `Typed.substB` itself (it is replaced by the exact version).
- FS: refutations are by `decide` only. The footprint uses only definitions, the bridge, and `Lib.pstep_abs_some`/`tabs_some`/`app_some` (Preserve's equation lemmas).
- FC: `Lib.pstep_preserves_mod_fuel`, `Lib.typeCheck_eq_typeCheckN`, `Lib.FuelCounterexample.deepArr`.

axioms:
```
'SystemF.Claims.tsubst_tvar_over_shift.claim_BS' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tsubst_tvar_over_shift.claim_FC_as_written_refuted' depends on axioms: [propext]
'SystemF.Claims.tsubst_tvar_over_shift.claim_FC_mod_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tsubst_tvar_over_shift.claim_FC_under_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tsubst_tvar_over_shift.claim_FS_step_refuted' depends on axioms: [propext]
'SystemF.Claims.tsubst_tvar_over_shift.claim_FS_checker_refuted' depends on axioms: [propext]
'SystemF.Claims.tsubst_tvar_over_shift.claim_FS_refuted' depends on axioms: [propext]
'SystemF.Claims.tsubst_tvar_over_shift.claim_FS_of_noTApp' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tsubst_tvar_over_shift.claim_P_iff_Pf_of_noTApp' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tsubst_tvar_over_shift.claim_noTApp_not_exact' depends on axioms: [propext]
'SystemF.Claims.tsubst_tvar_over_shift.claim_member_hasTApp' depends on axioms: [propext]
'SystemF.Claims.tsubst_tvar_over_shift.fcWitness_996_Pf' depends on axioms: [propext]
'SystemF.Claims.tsubst_tvar_over_shift.fsWitness_P' depends on axioms: [propext]
'SystemF.Claims.tsubst_tvar_over_shift.fsCheckerOnly_facts' depends on axioms: [propext]
'SystemF.Claims.tsubst_tvar_over_shift.missWitness_facts' depends on axioms: [propext]
'SystemF.Claims.tsubst_tvar_over_shift.reductCheckerDiff_facts' depends on axioms: [propext]
```

what was hard:
- BS really needs an *exact* substitution lemma. The library only types a substituted term up to subtyping, and a smaller reduct type could still be a subtype of the buggy one. Exactness needs promotion chains that commute with substitution. Each of b's four "cannot promote through the binder" alternatives needs its own argument: three generic hooks in `promote_substB_hit`/`promote_substB_avoid`, plus a type-avoidance invariant for "binder unused".
- The witnessed-position argument is clean once two variable facts are isolated. Bound chains go outward (`freeGe`), and a non-variable bound blocks `TVar m <: TVar z`. The polarity flip under `∀` extends the environment with either side's bound, so the invariant (`BoundsShape`) records only "non-variable", which both substitutions preserve.
- Family 2 needs its own buggy-substitution environment relation (`BodyEnv`), because the reduct's environment is substituted with the *buggy* `tsubst`. b's clean flags (`vs`, `bs[w].2`) are exactly what makes the relevant entries agree with the correct substitution.
- Technical friction:
  - `Lib.Promote`'s environment is auto-promoted to a parameter, so `induction` does not generalize hypotheses about it.
  - `pstep`'s overlapping `App`/`TApp` patterns, handled with `eq_N` lemmas and explicit head cases.
  - The FS quantification remains a sound pure footprint (`noTApp`) far from exact; an exact one would be control-flow.
