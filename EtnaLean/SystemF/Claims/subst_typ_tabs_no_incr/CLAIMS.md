# SystemF/subst_typ_tabs_no_incr claims

b: below a chain of `Abs`/`TAbs` binders (the prefix), the input is a type-application redex
`TApp (TAbs B body) a`. `body` starts with a binder chain (the spine), and some hit sits under
d ≥ 1 spine `TAbs`: (1) a spine annotation or bound mentions, in argument polarity, a variable
bound by a non-innermost spine `TAbs` or by the instantiated `TAbs B` (`hitTyp true`, `1 ≤ j ≤ d`);
(2) the spine ends in a variable bound by a spine `Abs` whose annotation mentions the innermost
spine `TAbs` variable in result polarity (`hitTyp false`, `j = 0`); or (3) the spine ends in an
application/type-application chain headed by such a variable, and following the arrow codomains
either (a) the result has a case-2 occurrence, (b) the eliminated type is `TVar 0` and `a`
(promoted by `promoteTVar 40` in the prefix environment) is `Top`/`∀` (applied) or `Top`/`→`
(type-applied), or (c) that is the last elimination, eliminating `a`'s promotion gives `Top`, and
the input's type at the end of the spine is not `Top`.
uses checker: yes (`getTyp 40 .Empty x.t` on the input, to read the input's type along its binders,
and `promoteTVar 40 e a` on the input's own type argument; nothing on shifted/substituted terms).

mutation touches: **step only**: `substTyp`'s `TAbs` clause (`substTyp t2 x (tshift 0 ty)` in place
of `substTyp t2 (1 + x) (tshift 0 ty)`), reached through `pstep`'s `TApp (TAbs _ _) _` clause. The
checker (`getVar`, `getBound`, `wf*`, `promoteTVar`, `subCheck`, `getTyp`, `typeCheck`) never calls
`substTyp`; `Bridge.lean` proves each equal to `Impl`'s (`Bridge.getTyp_eq`, `Bridge.typeCheck_eq`, …).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (proof `BS.bug_soundness`) | Over Sb's own code. The reduct's check fails at **every** fuel. Key facts: in the input's type a spine annotation `s` under `d` spine `TAbs` is `tsubst s d A` and in the reduct it is `tsubst s 0 A`, with `A = shiftN d a` (for a variable used `m` binders further in: `tsubst (shiftN m s) (m+d) A` against `tsubst (shiftN m s) m A`, `shiftN_tsubst`). `hit_false`: a `hitG` occurrence (= `hitTyp` with an offset) makes `subCheck` false in the polarity's direction, because the leaf is "`L <: TVar n` with every free variable of `L` `> n`" (`subCheck_tvar_false`, via `getBound_fvGe`) and `subCheck` is a conjunction over the shared `Arr`/`All` structure (`AF_*`). Case 3: `follow` / `getTyp_chain` read the chain's type on both sides; `promote_shiftN`: the reduct promotes `shiftN d a` to `none` or to `shiftN d` of `a`'s promotion, so 3b leaves the reduct untyped and 3c types it `Top` (`AF_top`). Invariant `BS.Inv` along the spine; `prefix_false` for the prefix. |
| FC as written | REFUTED (fuel) | `fc_refuted` (`FC.fc_refuted`) | Witness `FC.fcWitness 999` = `λd:deepArr 999. (ΛX<:⊤. ΛZ<:⊤. λz:Z. z) [⊤]` (case 2 of b, under a deep prefix annotation that `member` never inspects): valid, a member, and `SpecSf.prop_SinglePreserve = some false` because `subCheck 1000` must compare `deepArr 999` with itself under one arrow. `FC.fcWitness_998_Pf`: at depth 998 the same member passes, so this is a fuel failure only. Checked by `decide` (`maxRecDepth 200000`). |
| FC modulo fuel | RESTRICTED | `fc_mod_fuel` (`FC.fc_mod_fuel`) | `Lib.pstep_preserves_mod_fuel 40` applied directly (`Sf` is `Impl`): `∃ N, ∀ n ≥ N, Lib.typeCheckN n .Empty t' ty = true`. It holds for every input, so b plays no role. |
| FC under a fuel hypothesis (optional) | RESTRICTED | `fc_under_fuel_stability` | Hypothesis: the base checker's verdict on the reduct is the same at every fuel `n ≥ 1000` (`typeCheckN n = typeCheckN 1000`), i.e. fuel 1000 is enough. Follows from `Lib.pstep_preserves_mod_fuel`; holds for every input (b plays no role); REFUTED without the hypothesis (`fc_refuted`). |
| FS-step | REFUTED | `fs_step_refuted` (`fsWitness_facts`) | Witness `fsWitness` = `(ΛX<:⊤. ΛZ<:⊤. λy:Z. λw:⊤. w) [⊤]` (valid, not a member: `Z` is `TVar 0` in argument position, the variable used is `w : ⊤`). Sb steps to `ΛZ. λy:⊤. λw:⊤. w`, Sf to `ΛZ. λy:Z. λw:⊤. w`. A **collateral change**: `P` still holds (`fsWitness_P`). Not trivial: this is the conjunct the mutation touches. |
| FS-checker | PROVED (**trivial**) | `fs_checker` (`FS.fs_checker`) | Holds for **every** input, valid or not, member or not (`Bridge.getTyp_eq`): the mutation is in `substTyp`, which the checker never calls. Not evidence about b. |
| FS (conjunction) | REFUTED | `fs_refuted` | Through FS-step, same `fsWitness`. |
| FS quantified | RESTRICTED (one-sided, pure syntactic condition) + factoring | `fs_restricted`, `FS.pstep_eq_of_tappBodiesNoTAbs`, `FS.P_factor`, `P_iff_Pf_of_tappBodiesNoTAbs`, `member_not_tappBodiesNoTAbs`, `inexactWitness_facts`, `gapWitness_facts` | r = `tappBodiesNoTAbs`: no type-application redex `TApp (TAbs _ body) _` of the input has a `TAbs` anywhere in `body`. **r ⇒ Sb x = Sf x** (both conjuncts, for every term: `Sb.pstep = Impl.pstep`, using that the base step keeps `TAbs`-free terms `TAbs`-free and Sb's `substTyp` equals the base one on them). **Factoring** (`FS.P_factor`): P is SinglePreserve with the *base* checker applied to `Sb.pstep` (Sb's `getTyp`/`typeCheck` are Sf's), so P reads the composite only through the step and there are **no reduct-side checker differences**; hence r ⇒ (P ↔ Pf). **Footprint vs b**: b ⊆ ¬r (`member_not_tappBodiesNoTAbs`: every hit of b sits under a spine `TAbs`). r is **not exact**: `inexactWitness` = `(ΛX<:⊤. ΛZ<:⊤. λy:⊤. y) [⊤]` is in ¬r ∖ b and both steps agree. ¬r ∖ b with differing steps holds both **collateral change** (`fsWitness`: steps differ, P holds) and **predicate incompleteness** (`gapWitness` = `(ΛX<:⊤. ΛZ<:X. λy:Z. (λv:X. y) y) [⊤]`, OUTCOME.md's gap group "inner redex in the spine tail": not a member, steps differ, ¬P). An exact footprint would have to know the *stepped* body of each contracted type redex (whether an annotation under a nested `TAbs` mentions a variable in the window the two cutoffs treat differently after `pstep` has rewritten the body), i.e. replay `pstep`: that is a control-flow footprint, not given. |

effort (lines in the files, including doc comments and blank lines):
- BS: 929 lines (`BS.lean`: header 37; iterated shifts and the commutation `shiftN_tsubst` 70; `fvGe`,
  `getBound_fvGe`, `subCheck_tvar_false` 81; `AF`/`AFpol` closure 68; `hitG` and `hit_false` 94;
  checker inversion 80; `promote_shiftN` 33; elimination chains (`follow`, `getTyp_chain`,
  `chain_prefix`, `elimHit_decomp`) 163; stepping the spine 40; `Inv` 43; `tail_false` 117;
  spine / prefix / final 103).
- FS (+ quant): FS.lean 276 (header 25; checker, factoring 31; `noTAbs` preservation, `substTyp`
  agreement and `pstep_eq_of_tappBodiesNoTAbs` 157; b ⊆ ¬r 63) plus about 65 lines of witnesses and wrappers in
  `Claims.lean`.
- bridge: 159 lines (`Bridge.lean`: Sb's `tshift`, `tsubst`, `shift`, `shiftTyp`, `subst`,
  `fromMaybe`, `getVar`, `getBound`, `wfTyp`, `wfEnv`, `promoteTVar`, `subCheck`, `getTyp`,
  `typeCheck` equal Impl's; `substTyp` is the one that differs). BS uses only `tshift_eq` /
  `tsubst_eq` (to borrow one commutation law); FS uses the rest.
- FC: 62 lines (`FC.lean`); `Claims.lean` 119 (restatements and FS witnesses), `Axioms.lean` 20.
- BS uses Lib? **only a basic lemma**: `Lib.tshift_tsubst_le` (`Lib/Typ.lean`, the
  `tshift`/`tsubst` commutation law), through the bridge; no Lib metatheory (no `Sub`/`Typed`,
  weakening, substitution or preservation). FS uses Lib? only the `pstep` equation lemmas
  `Lib.pstep_abs_some`, `Lib.pstep_app_some`, `Lib.pstep_tapp_some` (in `FS.noTAbs_pstep`). FC uses
  `Lib.pstep_preserves_mod_fuel`, `Lib.typeCheck_eq_typeCheckN`, `Lib.FuelCounterexample.deepArr`.

axioms (`lake lean EtnaLean/SystemF/Claims/subst_typ_tabs_no_incr/Axioms.lean`):
```
'SystemF.Claims.subst_typ_tabs_no_incr.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.subst_typ_tabs_no_incr.fc_refuted' depends on axioms: [propext]
'SystemF.Claims.subst_typ_tabs_no_incr.FC.fcWitness_998_Pf' depends on axioms: [propext]
'SystemF.Claims.subst_typ_tabs_no_incr.fc_mod_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.subst_typ_tabs_no_incr.fc_under_fuel_stability' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.subst_typ_tabs_no_incr.fs_checker' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.subst_typ_tabs_no_incr.fs_step_refuted' depends on axioms: [propext]
'SystemF.Claims.subst_typ_tabs_no_incr.fsWitness_P' depends on axioms: [propext]
'SystemF.Claims.subst_typ_tabs_no_incr.fs_refuted' depends on axioms: [propext]
'SystemF.Claims.subst_typ_tabs_no_incr.fs_restricted' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.subst_typ_tabs_no_incr.member_not_tappBodiesNoTAbs' depends on axioms: [propext]
'SystemF.Claims.subst_typ_tabs_no_incr.P_iff_Pf_of_tappBodiesNoTAbs' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.subst_typ_tabs_no_incr.FS.P_factor' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.subst_typ_tabs_no_incr.inexactWitness_facts' depends on axioms: [propext]
'SystemF.Claims.subst_typ_tabs_no_incr.gapWitness_facts' depends on axioms: [propext]
```

what was hard:
- BS needed the right generalisations, not metatheory. (i) One leaf lemma for all of b's
  `hitTyp` cases: `hitG ok d m k s` with an offset `m`, so the same `hit_false` covers annotations
  (`m = 0`) and variables used `m` type binders below their binder (`shiftN m s`, moved over with
  `hitG_tshift` and the commutation `shiftN m (tsubst q 0 A) = tsubst (shiftN m q) m (shiftN m A)`).
  The replacement is abstracted to any `A` with free variables `≥ m + d + k`, which is what makes
  the `All` case go through. (ii) No reduct type is ever computed through `substTyp`: the spine
  invariant `Inv` records each spine variable's type on both sides (`shiftN (d-ds) s` against
  `shiftN (d-ds) (tsubst s 0 (shiftN ds a))`) and that the reduct environment's bounds beyond the
  spine are the prefix's shifted `d` times; stepping is handled by `fromMaybe`/`pstep` equations on
  binders and on application chains (the chain keeps its head and eliminations). (iii) Case 3b/3c
  needs only that promotion in the extended environment follows the same bound chain shifted
  (`promote_shiftN`), with fuel monotone in one direction; no `wf` reasoning, because a failed
  promotion only makes the reduct untyped, which also refutes P.
- `elimHit` recurses from the head while `getTyp` recurses from the outside; `follow` plus
  `chain_prefix` (a chain with eliminations `es ++ es'` contains a chain with `es` whose
  untypedness propagates) bridge the two orders.
- FS has no clean exact footprint: whether the changed clause matters depends on the stepped body.
