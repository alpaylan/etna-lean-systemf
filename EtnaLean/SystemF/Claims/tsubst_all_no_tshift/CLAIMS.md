# SystemF/tsubst_all_no_tshift claims
b: the input is a chain of `Abs`/`TAbs` binders around one type redex `TApp (TAbs B body) A`, where `body` is itself a chain of `Abs`/`TAbs` binders ending in a head `Var j` or `App (Var j) u`. The redex variable X occurs under at least one of the body's own type abstractions, either (1) in an `Abs` annotation or `TAbs` bound of the body, or (2) in the type that becomes the body's result type (the annotation of the binder `j` names; for `App (Var j) u`, the codomain `c` of that annotation `Arr d c`, or of the bound `Arr d c` of the body `TAbs` the annotation names). In addition, `A` has a free type variable that ends up at a positive position of the body's type. In case (2) with the result type written before any body `TAbs` (`xs = 0`), the free variable must reach at least as far outward as X is deep inside the annotation's own `All`s (`k ≥ e`). In short, a type instantiation `[X := A]` with a non-closed `A`, where X is used under a type binder of the body and the mismatch lands at a covariant place of the result type. uses checker: no (`member` is purely structural).
mutation touches: both. Only `tsubst`'s `All` clause changes: `All (tsubst ty1 x ty') (tsubst ty2 (1+x) ty')` in place of `… (tshift 0 ty')`. Through it, the step changes (`substTyp`, so `pstep` at type β-redexes, on annotations that contain the redex variable under their own `All`) and so does the checker (`getTyp`'s `TApp` clause `tsubst ty12 0 ty2`, so `typeCheck`). `tshift`, `shift`, `shiftTyp`, `subst`, `getBound`, `getVar`, `wfTyp`, `wfEnv`, `promoteTVar` and `subCheck` are unchanged (`Bridge.lean`).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `BS_proved` (proof `BS.bug_soundness`) | The reduct's `typeCheck` is false at **every** fuel, so fuel plays no part. A member always steps (`outer_mis`). If the reduct has a type `T'`, it **mismatches** the input type `T` (`Mis true T' T`): along a path of shared `Arr`/`All` constructors that arrives at polarity `+`, `T'` has `TVar i` where `T` has `TVar j` with `j < i`. `Mis.subCheck_false` then refutes `T' <: T` in any environment, because `getBound e y` only reaches variables `> y` (`subCheck_tvar_false`). The mismatch comes from three lemmas. `mis_ann` (annotations/bounds): `tsubst ann nt (↑ⁿᵗA)` vs `tsubst ann nt A`. `mis_result` (the head's result type): `↑ˢ(tsubst ty xs (↑ˣˢA))` vs `tsubst (↑ˢty) nt A` with `nt = xs + s`, which is where `k ≥ e` is needed when `xs = 0`. `mis_copy` (the copies of `A`): at a free variable of `A` the reduct's index is larger. The environments of the two body walks are related by `Inv` (`getVar`/`getBound` give `↑ⁿᵗ⁻ˣʳ` of the input annotation and of its substituted reduct version). |
| FC as written | REFUTED (fuel) | `FC_refuted` (`fcWitness`) | Fuel witness `λ_:deepArr 999. ΛX<:Top. (ΛY<:Top. ΛZ<:Top. λx:Y. x) [X]` (the smallest member under an outer annotation that `getTyp 40` never compares). It is valid and a member (`fcWitness_valid`, `fcWitness_member`), and `SpecSf.prop_SinglePreserve = some false` (`fcWitness_prop_base`, by `decide`, `maxRecDepth 200000`). With `deepArr 998` the result is `some true` (`fcWitnessN_998_prop_base`). b does not exclude fuel failures, because outer `Abs` annotations are unconstrained. |
| FC modulo fuel | RESTRICTED | `FC_mod_fuel` (`fix_correctness_mod_fuel`) | This is `Lib.pstep_preserves_mod_fuel 40` applied directly (Sf is Impl, so no bridge is needed). It holds for every input, so b plays no role: `Valid` and `member` are unused. |
| FC under a fuel hypothesis (optional) | RESTRICTED | `FC_under_fuel` (`fix_correctness_under_fuel_stability`) | Hypothesis: the base checker's verdict on the reduct is the same at every fuel `n ≥ 1000` (fuel 1000 is enough). The result follows from `Lib.pstep_preserves_mod_fuel` and holds for every input, so b plays no role. Without the hypothesis it is REFUTED (`FC_refuted`). |
| FS-step | REFUTED | `FS_step_refuted` (`fsStepWitness`) | Witness `ΛX<:Top. (ΛY<:Top. λx:(∀Z<:Top. Y). x) [X]` (5 term nodes; an `#eval` enumeration up to 4 nodes over a small annotation set found nothing). The body has no `TAbs`, so it is not a member. Sb's reduct annotation is `∀Z. Z`, Sf's is `∀Z. X`. Not trivial. It is a collateral change: P holds (`collateral_witness`). |
| FS-checker | REFUTED | `FS_checker_refuted` (`fsCheckerWitness`) | Witness `ΛX<:Top. λf:(∀Y<:Top. ∀Z<:Top. Y). f [X]` (4 term nodes, no redex, so not a member). Sb types `f [X]` at `∀Z. Z`, Sf at `∀Z. X`. Not trivial. |
| FS (conjunction) | REFUTED | `FS_refuted` (`fs_refuted`) | Refuted through FS-step, with the same `fsStepWitness`. |
| FS quantified | RESTRICTED (clean sufficient condition plus factoring; not an exact footprint) | `FS_restricted`, `fs_of_tappArgsClosed`, `prop_eq_of_tappArgsClosed`, `P_iff_Pf_of_tappArgsClosed`, `member_sub_tappArgsOpen`, `tsubst_eq_iff`, `inexact_witness`, `masked_witness`, `miss_witness`, `collateral_witness` | See below. |

FS quantified, in detail:
- **The mutated helper, exactly** (`tsubst_eq_iff`, via `tsubst_agree_iff`): `Sb.tsubst T x S = Sf.tsubst T x S ↔ ∀ d, OccAt x d T → 1 ≤ d → Lib.tcl 0 S`. The two differ exactly when the substituted variable occurs under an `All` of `T` and `S` is not closed.
- **r = `tappArgsClosed t`**: every type-application argument `TApp _ ty` of `t` is a closed type. This is a pure input condition, with no simulation.
  - `r x → Sb x = Sf x` on the pair (`fs_of_tappArgsClosed`). Neither `Valid` nor `¬b` is needed. Both `substTyp` (at a redex with a closed argument) and `getTyp`'s `TApp` clause then call `tsubst` with a closed argument.
  - **Factoring lemma**: under r, `SpecSb.prop_SinglePreserve x.t = SpecSf.prop_SinglePreserve x.t`, so `P x ↔ Pf x` (`prop_eq_of_tappArgsClosed`, `P_iff_Pf_of_tappArgsClosed`). This also covers the variant's own reduct checker: Sf's step keeps type-application arguments closed (`tappArgsClosed_pstep`), and the two `getTyp`s agree at every fuel, in every environment, on such terms (`getTyp_agree`). So under r **there are no reduct-side checker differences**.
  - **b ⊆ ¬r** (`member_sub_tappArgsOpen`): a member's redex argument `A` has a free variable (`hasFreeAt`).
  - **r is not exact.** There is ¬r with `Sb x = Sf x` in two ways. `inexact_witness`, `ΛX. (ΛY. λx:Y. x) [X]`: the argument is open but there is no `All` to go under. `masked_witness`, `ΛX. λf:(∀Y.∀Z.Y). (λg:Top. g) (f [X])`: the buggy `tsubst` fires in the checker, but its result is compared only with `Top`, so the pair agrees. Masking defeats any exact footprint phrased as "which `tsubst` calls fire". The only exact footprint over the pair would be a **control-flow footprint** that replays `pstep`/`substTyp` and `getTyp`/`promoteTVar` to see whether a differing `tsubst` result survives into the pair. None is claimed.
  - **¬r ∖ b** contains all three of the following.
    - Predicate incompleteness: `miss_witness`, the blind report's shortest miss of group (c), `ΛX. (ΛY<:X. ΛZ. ΛW<:Y. λx:(Top→W). x) [X]` with X only in a `TAbs` bound, at a negative position. It is valid, not a member, `¬P` and `Pf`. The step agrees and the checker differs.
    - Collateral change: `collateral_witness = fsStepWitness`. It is valid, not a member, and P holds, yet both halves of the pair differ, consistently.
    - Agreement: `inexact_witness` and `masked_witness`.
  - **Reduct-side checker difference** (`masked_witness`): the input pair agrees, but on the common reduct `ΛX. λf:(∀Y.∀Z.Y). f [X]`, `Sb.getTyp 1000` and `Sf.getTyp 1000` give different types (`∀Z. Z` vs `∀Z. X` in the codomain). Both verdicts are `some true` here. Under r, there is no reduct-side difference (factoring lemma).

effort (non-blank lines, doc comments included):
- BS: 531 (`BS.lean`). It is self-contained over Sb's definitions. Of this, 25 lines are the header, 69 `fvGe` / `subCheck_tvar_false`, 42 `Mis`, 23 `shiftN`, 82 the three mismatch lemmas, 48 `Inv`, 194 the `pstep`/`getTyp` chain lemmas and the body walk, and 48 the spine and the verdict.
- FS (+ quantification): 448 (`FS.lean`). This splits into witnesses 19, `tsubst_eq_iff` 81, `tappArgsClosed` agreement + preservation + factoring 222, b ⊆ ¬r 62, and footprint witnesses 40. FS imports `shiftN` from `BS.lean`.
- FC: 60 (`FC.lean`).
- Statements index: 49 (`Claims.lean`).
- Bridge: 0 lines for Sf/Impl (Sf exports Impl, so it is `rfl`). The unchanged-helper bridge Sb ↔ Sf is 69 lines (`Bridge.lean`: `tshift_eq` … `subCheck_eq`) and is used only by FS.

BS/FS uses Lib?
- BS: **no** (only the buggy definitions and its own lemmas).
- FS: only syntactic and basic lemmas: `Lib.tcl`, `Lib.tcl_mono`, `Lib.tshift_tvar`/`tshift_all`/`tsubst_tvar`/`tsubst_all` (equation lemmas), and `Lib.pstep_{abs,tabs,app,tapp}_some` (Preserve's `pstep` equation lemmas). It uses no typing relations, weakening, narrowing or preservation.
- FC: `Lib.pstep_preserves_mod_fuel`, `Lib.typeCheck_eq_typeCheckN` and `Lib.FuelCounterexample.deepArr`.

axioms:
```
'SystemF.Claims.tsubst_all_no_tshift.BS_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tsubst_all_no_tshift.FC_refuted' depends on axioms: [propext]
'SystemF.Claims.tsubst_all_no_tshift.fcWitnessN_998_prop_base' depends on axioms: [propext]
'SystemF.Claims.tsubst_all_no_tshift.FC_mod_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tsubst_all_no_tshift.FC_under_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tsubst_all_no_tshift.FS_step_refuted' depends on axioms: [propext]
'SystemF.Claims.tsubst_all_no_tshift.FS_checker_refuted' depends on axioms: [propext]
'SystemF.Claims.tsubst_all_no_tshift.FS_refuted' depends on axioms: [propext]
'SystemF.Claims.tsubst_all_no_tshift.FS_restricted' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tsubst_all_no_tshift.member_sub_tappArgsOpen' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.tsubst_all_no_tshift.tsubst_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tsubst_all_no_tshift.prop_eq_of_tappArgsClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tsubst_all_no_tshift.inexact_witness' depends on axioms: [propext]
'SystemF.Claims.tsubst_all_no_tshift.masked_witness' depends on axioms: [propext]
'SystemF.Claims.tsubst_all_no_tshift.miss_witness' depends on axioms: [propext]
'SystemF.Claims.tsubst_all_no_tshift.collateral_witness' depends on axioms: [propext]
```

what was hard:
- **BS without computing the reduct's type in general.** `Mis` sidesteps this. It is an existential "one bad leaf on a shared path at polarity +" relation, and it refutes `subCheck` at every fuel and in every environment. So the proof never needs reflexivity of the shared parts: any earlier failing conjunct is also a `false`.
- **The two shifting regimes.** The input type inserts `A` unshifted at every depth. The reduct inserts `↑ⁿᵗA` at an annotation, and the head's type is additionally shifted by `getVar`/`getBound`, at cutoff `e` inside the annotation's own `All`s. One generic copy lemma, `mis_copy` with cutoffs `e + d` and `d`, covers both the annotation case (`s = 0`) and the result case. The `k ≥ e` side condition of b is exactly its `e ≤ c` hypothesis.
- **Equation lemmas for the overlapping matches** of `bodyHit` (`bodyHit.eq_3` with not-`Abs`/not-`TAbs` side conditions), `resultSource` and `pstep`. Hypotheses such as `aa[j]?` did not rewrite inside the nested matcher, so the two `resultSource` head cases are extracted by a separate `split` lemma (`resultSource_app_var`).
- **No clean exact footprint.** `masked_witness` shows that a firing buggy `tsubst` does not imply a pair difference.
