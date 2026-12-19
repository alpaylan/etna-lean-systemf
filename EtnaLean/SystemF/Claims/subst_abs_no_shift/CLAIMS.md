# SystemF/subst_abs_no_shift claims

b: the closed term is a chain of `Abs`/`TAbs` binders around one β-redex `App (Abs B body) (Var k)`
whose argument is a variable. `body` is only a chain of `Abs`/`TAbs` binders ending in the variable
the redex λ binds, with m ≥ 1 inner λs between the redex λ and that occurrence. At the occurrence,
the binder that index k names when read there (inner λ k if k < m, otherwise index k+1 of the
occurrence environment) has a type that is not a subtype (`subCheck 1000`, type binders only) of
the occurrence's type (the redex λ's variable type there). In short: a variable argument goes under
a λ, the λ captures it, and the capturing binder's type does not fit where the variable is used.
uses checker: yes (`getVar` and `subCheck` at fuel 1000 on the input's own binder types; no
`getTyp`/`typeCheck`/`promoteTVar`/`getBound`/`wf*`).

mutation touches: **step only**: `subst`'s `Abs` case (`subst t2 (1 + x) t'` instead of
`subst t2 (1 + x) (shift 0 t')`). The checker (`getVar`, `getBound`, `wf*`, `promoteTVar`, `subCheck`,
`getTyp`, `typeCheck`) never calls `subst`, so it is the base checker (`Bridge.getTyp_eq`,
`Bridge.typeCheck_eq`, …).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `SystemF.Claims.subst_abs_no_shift.bs` (`BS.bug_soundness`) | Every valid member steps (`pstep` contracts exactly the one redex; the chain has none) to the spine around `chain(Var k)`. The input's and the reduct's types share their `Arr`/`All` prefix, so `subCheck 1000` descends to `subCheck n' ebo capTy occTy` with `n' ≤ 1000`, which b says is false at 1000, hence at `n'` (fuel monotonicity). Written over Sb's own checker; no bridge, no Lib. |
| FC as written | REFUTED (fuel) | `fc_as_written_refuted` (`FC.fc_refuted`) | Witness `fcWitness 999` = `λd:deepArr 999. λa:⊤→⊤. (λb:⊤→⊤. λc:⊤. b) a`: valid, a member, and `Spec.prop_SinglePreserve = some false` because `subCheck 1000` must compare `deepArr 999` with itself under one arrow. `fcWitness 998` is a member with Pf true (`FC.fcWitness_998_Pf`), so the failure is fuel only. b does not exclude deep annotations (the deep binder is outside the redex and is never compared by `member`). |
| FC modulo fuel | RESTRICTED | `fc_mod_fuel` (`FC.fc_mod_fuel`) | Direct from `Lib.pstep_preserves_mod_fuel` (Sf is Impl, no bridge): `∃ N, ∀ n ≥ N, Lib.typeCheckN n .Empty t' ty = true`. Holds for every input; b plays no role. |
| FC under a fuel hypothesis (optional) | not attempted | — | A depth-bound version would need explicit fuel accounting; Lib's completeness lemmas give only an existential `N`. |
| FS-step | REFUTED | `fs_step_refuted` (`FS.fs_step_refuted`) | Witness `λa:⊤. (λb:⊤. λc:⊤. b) a` (valid, not a member: the capturing type `⊤` fits `⊤`): Sb steps to `λa. λc. c`, Sf to `λa. λc. a`. P and Pf both hold on it (`FS.fsStepWitness_P`), so this is a collateral change. |
| FS-checker | PROVED (**trivial**) | `fs_checker` (`FS.fs_checker`) | Holds for **every** input (`Bridge.getTyp_eq`): the mutation does not touch the checker. Not evidence about b. |
| FS (conjunction) | REFUTED | `fs_refuted` | Same witness as FS-step. |
| FS quantified | one-sided clean footprint (pure input condition) + factoring | `fs_quantified`, `FS.pstep_eq_of_redexArgsClosed`, `FS.P_factor`, `FS.P_iff_Pf_of_redexArgsClosed`, `FS.redexArgsClosed_of_member`, `FS.notClosed_sameStep`, `FS.gap_incomplete` | r = `redexArgsClosed`: every β-redex `App (Abs _ _) a` of the input has an argument `a` without free term variables. **r ⇒ Sb x = Sf x** (both conjuncts) and **P x ↔ Pf x**, for every input (no Valid needed). **Factoring**: `P_factor`: P is the base property's shape applied to Sb's step, read through the *base* checker (Sb's `getTyp`/`typeCheck` are Sf's), so P sees the composite only through the step; **no reduct-side checker differences** exist (`Bridge.typeCheck_eq`). **Footprint vs b**: b ⊆ ¬r (`redexArgsClosed_of_member`: every member's redex argument is a free `Var k`). r is **not exact**: ¬r does not imply a change (`notClosed_sameStep`: `λa:⊤. (λb:⊤. b) a` has a free argument, nothing captures it, steps agree). **¬r ∖ b** contains both *predicate incompleteness* (valid non-members with ¬P, one per OUTCOME.md gap group: `gap1` non-variable argument, `gap2` captured variable used in an application, `gap3` a parallel inner redex; `gap_incomplete`) and *collateral change* (the FS-step witness: step changes, P holds). An exact footprint would have to follow `pstep`'s recursion (whether a contracted redex's stepped body has the bound variable under a λ and its stepped argument a free variable, with possible cancellation between nested redexes): that would be a control-flow footprint; not attempted. |

effort (lines in the files, including doc comments and blank lines):
- BS: 324 lines (`BS.lean`: header 21, fuel monotonicity of `subCheck` 50, descent / `getTyp` inversion 75,
  `Ins` + `getVar_capturingIndex` 28, chain / redex / spine / final 150).
- FS (+ quant): 426 lines (`FS.lean`: header 23, FS-checker, FS-step, FS and collateral witness 28; the
  quantification 375: free-variable bound `fvLt`, shift/subst/pstep preserve it 188, buggy = base
  `subst` on closed arguments and `pstep` under r 96, factoring 22, footprint vs b and witnesses 69).
- bridge: 94 lines (`Bridge.lean`: Sb's `tshift`, `tsubst`, `shift`, `shiftTyp`, `substTyp`,
  `fromMaybe`, `getVar`, `getBound`, `wfTyp`, `wfEnv`, `promoteTVar`, `subCheck`, `getTyp`,
  `typeCheck` equal Impl's). Used only by FS; BS does not need it.
- FC: 41 lines (`FC.lean`); `Claims.lean` 62 (restatements), `Axioms.lean` 15.
- BS/FS uses Lib? **no** for both: BS uses only Sb's definitions; FS uses the bridge and the
  definitions (no Lib lemma). FC uses Lib (`FuelCounterexample.deepArr`, `pstep_preserves_mod_fuel`).

axioms (`lake lean EtnaLean/SystemF/Claims/subst_abs_no_shift/Axioms.lean`):
```
'SystemF.Claims.subst_abs_no_shift.bs' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.subst_abs_no_shift.fc_as_written_refuted' depends on axioms: [propext]
'SystemF.Claims.subst_abs_no_shift.FC.fcWitness_998_Pf' depends on axioms: [propext]
'SystemF.Claims.subst_abs_no_shift.fc_mod_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.subst_abs_no_shift.fs_step_refuted' depends on axioms: [propext]
'SystemF.Claims.subst_abs_no_shift.fs_checker' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.subst_abs_no_shift.fs_refuted' depends on axioms: [propext]
'SystemF.Claims.subst_abs_no_shift.fs_quantified' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.subst_abs_no_shift.FS.P_factor' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.subst_abs_no_shift.FS.fsStepWitness_P' depends on axioms: [propext]
'SystemF.Claims.subst_abs_no_shift.FS.notClosed_sameStep' depends on axioms: [propext]
'SystemF.Claims.subst_abs_no_shift.FS.gap_incomplete' depends on axioms: [propext]
```

what was hard:
- BS needed no metatheory, only the right generalisation: one induction down the chain, carrying
  the insertion relation `Ins m e2 e1` between the reduct's and the input's typing environments
  (which gives `getVar e1 (capturingIndex k m) = getVar e2 k`) and the separate type-binder
  environment of `subCheck`. The checker's fuel works out because `getTyp` spends no fuel on
  `Abs`/`TAbs`/`Var`, each equal `Arr`/`All` head costs `subCheck` one unit, and `subCheck` is
  monotone in fuel (proved here). If the reduct does not type at all, `typeCheck` is false anyway.
- The equation lemmas of the overlapping `pstep` / `subCheck` / `capturedRedex` patterns: the
  non-`Abs` `App` and non-`TAbs` `TApp` cases are enumerated by constructor (or go through
  `pstep.eq_3` / `eq_6` with their side conditions).
- FS: there is no simple exact footprint. Whether the two steps differ depends on stepped
  subterms (inner redexes can move the bound variable under a λ, `subst` is not injective), so
  the clean footprint is one-sided; the exact one would be control-flow.
