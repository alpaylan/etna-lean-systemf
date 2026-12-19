# SystemF/subst_abs_no_incr claims

b: the input has a β-redex `App (Abs T body) arg`. Inside `body`, below at least one abstraction, a
variable `Var h` is bound inside the redex (`a` abstractions between the redex binder and the
occurrence, `1 ≤ a`, `h ≤ a`). After the buggy reduction it stands for the entity one binder further
in (binder `h-1`, or `arg` when `h = 0`); its "rebound type" is that entity's type. b holds when this
provably breaks the type, in one of two ways: (a) **ill-typed reduct**: the redex is at a position
that reduction keeps in place, and inside the body, at a kept position, the variable is applied
(`App (Var h) u` / `TApp (Var h) ty`), and with the rebound types the application cannot type (the
promoted head is not an arrow / `∀`, or a variable argument / the type argument is not a subtype of
the domain / bound); (b) **wrong type at the top**: the input is a spine of `Abs`/`TAbs` over the
redex, the body is a binder chain ending in a leaf `Var h`, `App (Var h) u` or `TApp (Var h) ty`, and
the leaf's type after reduction (rebound type, codomain of the rebound arrow, or closed body of the
rebound `∀`) is not a subtype of the leaf's type in the input (type-variable environment of the spine
and chain bounds). For `h = 0`, `arg` must be redex-free, and under a type abstraction of the body
its type is used only when closed, or only for its head constructor.
uses checker: yes. `getTyp 40` on input subterms (`arg`, the leaf, `Var h`) in environments built
from the input's binders; `getVar` there; `promoteTVar 1000` and `subCheck 1000` on those types and
on input annotations; no `tshift` / `tsubst`, no `wf*` directly.

mutation touches: **step only**: `subst`'s `Abs` case (`Abs ty1 (subst t2 x (shift 0 t'))`, the
index is not incremented). The checker (`getVar`, `getBound`, `wf*`, `promoteTVar`, `subCheck`,
`getTyp`, `typeCheck`) never calls `subst`, so it is the base checker (`Bridge.getTyp_eq`,
`Bridge.typeCheck_eq`, …).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `SystemF.Claims.subst_abs_no_incr.bs` (`BS.bug_soundness`) | Both disjuncts of b imply a redex (`redexFree = false`), so the buggy `pstep` steps (`pstep_of_not_redexFree`). `Walk` tracks a position inside the redex body: input environment `e` (with the redex binder `T`), reduct environment `E` (without it), and the term `s` the buggy `subst` puts for `Var 0` there (the stepped argument shifted once per binder). The reduct's `Var h` gets exactly the type / promotion that b's `reboundTyp` / `promoted` / `reboundHead` compute (`reboundTyp_spec`, `reboundPromoted_spec`, `reboundHead_spec`; for `h = 0` via `Lib` weakening of `Typed` / `Promote` and their determinism, up to `tshift 0`ⁿ, which keeps head constructors and closed types), and `subCheck` / `promoteTVar` in `E` equal those in `e` (`EnvEq`, fuelled). (a): the reduct has the misused application at the kept position and `getTyp 1000` rejects it; `getTyp` is strict, so the whole reduct is untyped (`illTypedRedex_bs`). (b): input and reduct types share the spine/chain `Arr`/`All` prefix, `subCheck` descends to the leaf, where b's `subCheck 1000 … = false` holds at the smaller fuel by monotonicity (`spineChainRedex_bs`). |
| FC as written | REFUTED (fuel) | `fc_as_written_refuted` (`FC.fc_refuted`) | Witness `fcWitness 999` = `λd:deepArr 999. λa:⊤→⊤. (λb:⊤→⊤. λc:⊤. b) a`: valid, a member (case (b): `b` would read `c : ⊤`, not `<: ⊤→⊤`), and `Pf` fails because the base reduct's `subCheck 1000` compares `deepArr 999` with itself under one arrow. `fcWitness 998` is a member with Pf true (`FC.fcWitness_998_Pf`), so the failure is fuel only. b never looks at the outer binder, so it does not exclude deep annotations. Checked by `decide` (`maxRecDepth 200000`). |
| FC modulo fuel | RESTRICTED | `fc_mod_fuel` (`FC.fc_mod_fuel`) | Direct from `Lib.pstep_preserves_mod_fuel` (Sf is Impl): `∃ N, ∀ n ≥ N, Lib.typeCheckN n .Empty t' ty = true`. Holds for every input; b plays no role. |
| FC under a fuel hypothesis (optional) | not attempted | — | Lib's completeness lemmas give only an existential `N`; a depth bound would need explicit fuel accounting through preservation. |
| FS-step | REFUTED | `fs_step_refuted` (`FS.fs_step_refuted`) | Witness `λa:⊤. (λb:⊤. λc:⊤. b) a` (valid, not a member: the rebound type `⊤` fits `⊤`): Sb steps to `λa. λc. c`, Sf to `λa. λc. a`. P and Pf both hold on it (`FS.fsStepWitness_P`): collateral change. |
| FS-checker | PROVED (**trivial**) | `fs_checker` (`FS.fs_checker`) | Holds for **every** input (`Bridge.getTyp_eq`): the mutation does not touch the checker. Not evidence about b. |
| FS (conjunction) | REFUTED | `fs_refuted` | Same witness as FS-step. |
| FS quantified | one-sided clean footprint (pure input condition) + factoring | `fs_quantified`, `FS.pstep_eq_of_redexBodiesAbsFree`, `FS.P_factor`, `FS.P_iff_Pf_of_redexBodiesAbsFree`, `FS.redexBodiesAbsFree_of_member`, `FS.notAbsFree_sameStep`, `FS.gap_incomplete` | r = `redexBodiesAbsFree`: no β-redex body `App (Abs _ body) _` of the input contains an `Abs`. **r ⇒ Sb x = Sf x** (both conjuncts) and **P x ↔ Pf x**, for every input (no Valid needed): the buggy `subst` differs from the base one only under an `Abs`, and the base step keeps `Abs`-free bodies `Abs`-free. **Factoring**: `P_factor`: P is the base property's shape applied to Sb's step read through the *base* checker (Sb's `getTyp` / `typeCheck` are Sf's), so P sees the composite only through the step; **no reduct-side checker differences** exist (`Bridge.typeCheck_eq`). **Footprint vs b**: b ⊆ ¬r (`redexBodiesAbsFree_of_member`: both disjuncts of b need `1 ≤ a`, an `Abs` inside a redex body). r is **not exact**: `λd:⊤. (λa:⊤. λb:⊤. d) d` is ¬r but its steps agree (the variable under the inner λ points outside the redex; `notAbsFree_sameStep`). **¬r ∖ b** contains both *predicate incompleteness* (valid non-members with ¬P, OUTCOME.md's gap examples: `gap1` reducing argument, `gap2` inner redex decides the leaf, `gap3` redex inside a type redex; `gap_incomplete`) and *collateral change* (the FS-step witness: the step changes, P holds). An exact footprint would have to compare the two `subst`s on the *stepped* body (whether, after `pstep` of the body, some variable at depth k ≥ 1 has index ≤ k), i.e. replay `pstep`: that would be a control-flow footprint; not attempted. |

effort (lines in the files, including doc comments and blank lines):
- BS: 1091 lines = `BS.lean` 589 (header 29; `Walk` + weakening along it 45; rebound specs 101;
  (a) misuse, `headMisuse` / `illTypedRedex` 216; (b) chain / spine / final 196) + `Basic.lean` 502
  (header 23; `getTyp` inversion / strictness 105; fuel monotonicity of `subCheck` 73; `EnvEq`
  (fuelled `promoteTVar` / `subCheck` unchanged by removing a term binding) 68; determinism of
  `Typed` / `Promote` 14; `tshN` and closed types 80; buggy `pstep` / `redexFree` / `fm` 116; buggy
  `subst` equations 22).
- FS (+ quant): 425 lines (`FS.lean`: header 23; FS-checker, FS-step, FS and collateral witness 28;
  footprint r, base step keeps `Abs`-freeness, buggy = base `subst` on `Abs`-free terms, `pstep`
  under r 173; factoring 23; b ⊆ ¬r 155; witnesses 22). It reuses four one-line equation lemmas of
  `BS.lean` (`headMisuse_app` / `_tapp`, `illTypedRedex_app` / `_tapp`).
- bridge: 94 lines (`Bridge.lean`: Sb's `tshift`, `tsubst`, `shift`, `shiftTyp`, `substTyp`,
  `fromMaybe`, `getVar`, `getBound`, `wfTyp`, `wfEnv`, `promoteTVar`, `subCheck`, `getTyp`,
  `typeCheck` equal Impl's). Used by BS and FS (b and P are written over Sb's checker).
- FC: 42 lines (`FC.lean`); `Claims.lean` 63 (restatements), `Axioms.lean` 15.
- BS/FS uses Lib? **BS: yes**, the fuel-free relations and weakening, not the metatheory
  (soundness / completeness `typed_of_getTyp`, `promote_of_promoteTVar`, `sub_of_subCheck`,
  `getTyp_of_typed`, `promoteTVar_of_promote` (for determinism); `Typed.wf`, `Promote.wf`,
  `Sub.wf`; `Typed.weakenV` / `weakenB`, `Promote.weakenV` / `weakenB`, `InsV` (`getBound`, `nb_eq`,
  `wfEnv_iff`, `getVar_lt`, `getVar_ge`), `InsB.here`; `wfTyp_eq`, the `tshift` / `tsubst` /
  `getBound` / `getVar` / `wfEnv` equation lemmas). No transitivity, narrowing, substitution or
  preservation lemma. **FS: no** (definitions and the bridge only). FC uses Lib
  (`FuelCounterexample.deepArr`, `pstep_preserves_mod_fuel`).

axioms (`lake lean EtnaLean/SystemF/Claims/subst_abs_no_incr/Axioms.lean`):
```
'SystemF.Claims.subst_abs_no_incr.bs' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.subst_abs_no_incr.fc_as_written_refuted' depends on axioms: [propext]
'SystemF.Claims.subst_abs_no_incr.FC.fcWitness_998_Pf' depends on axioms: [propext]
'SystemF.Claims.subst_abs_no_incr.fc_mod_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.subst_abs_no_incr.fs_step_refuted' depends on axioms: [propext]
'SystemF.Claims.subst_abs_no_incr.fs_checker' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.subst_abs_no_incr.fs_refuted' depends on axioms: [propext]
'SystemF.Claims.subst_abs_no_incr.fs_quantified' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.subst_abs_no_incr.FS.P_factor' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.subst_abs_no_incr.FS.fsStepWitness_P' depends on axioms: [propext]
'SystemF.Claims.subst_abs_no_incr.FS.notAbsFree_sameStep' depends on axioms: [propext]
'SystemF.Claims.subst_abs_no_incr.FS.gap_incomplete' depends on axioms: [propext]
```

what was hard:
- BS is a statement about the reduct at a position *inside* a contracted redex body, so the proof
  needs the right invariant (`Walk`): input environment, reduct environment without the redex
  binder, and the shifted argument the buggy `subst` carries (index stays `0` through every `Abs`
  and `TAbs`). Along kept positions `pstep` preserves the term's shape (`fm_abs`, `fm_app`, …), and
  `getTyp` is strict, so one ill-typed spot kills the reduct.
- The `h = 0` cases mix fuels: b types `arg` with `getTyp 40` and promotes with
  `promoteTVar 1000` in the redex's environment, the reduct types the shifted argument with
  `getTyp 1000` under extra binders. Going through `Lib`'s fuel-free relations (soundness of the
  fuelled success, weakening, determinism via completeness) avoids proving fuel monotonicity of
  `getTyp`; only `subCheck` needed monotonicity (for the `Arr` / `All` descent in case (b)).
- The `promoteTVar` / `subCheck` comparisons between `e` and `E` must be fuel-exact (b's
  `subCheck 1000` is false; the reduct's `subCheck 1000` would be true): `EnvEq`, by induction on
  the fuel, needs well-formedness of `e`, which b provides through a successful `promoted`
  (case (a)) or the input's typing at the leaf (case (b)).
- FS: no simple exact footprint; whether the two steps differ depends on the stepped body (inner
  redexes and type redexes move variables), so the clean footprint is one-sided.
