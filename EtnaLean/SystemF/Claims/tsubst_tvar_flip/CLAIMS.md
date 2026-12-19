# SystemF/tsubst_tvar_flip claims
b: member holds when either (1) the input has a redex and the type the buggy checker gives the closed input (`getTyp 40 .Empty t`) mentions a type variable that no binder binds, or (2) the input has exactly one redex, a type application `(ΛX<:B. body)[A]` under at least one `TAbs`, and some annotation of `body` (an `Abs` type, a `TAbs` bound or a `TApp` argument) mentions the input's outermost type variable; uses checker: yes (one call, `Sb.getTyp 40 .Empty x.t` on the input, as in `Valid`)

mutation touches: both. Only `tsubst` changes (its `TVar` case: `y < x` gives `TVar (y-1)`, `y > x` gives `TVar y`). The step reaches it through `substTyp` at a `TApp (TAbs _ _) _` redex of `pstep`. The checker reaches it through `getTyp`'s `TApp` rule, both on the input (`getTyp 40`) and on the reduct (`typeCheck`). `tshift`, `shift`, `shiftTyp`, `subst`, `getBound`, `getVar`, `wfTyp`, `wfEnv`, `subCheck` and `promoteTVar` are unchanged (`Bridge.lean`).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `claim_BS` (`bs`, BS.lean) | Clause (1): `hasRedex` gives a step (`pstep_isSome_of_hasRedex`). The reduct check ends in `subCheck 1000 .Empty _ T`, and a successful `subCheck` has closed sides (`subCheck_closed`, via `Bridge.subCheck_eq` + `Lib.sub_of_subCheck` + `Lib.Sub.wf`), so an unclosed `T` fails. Clause (2): the single redex is contracted in place (`step_of_polyRedex`). The buggy `tsubst` keeps indices above its cutoff (`tsubst_keeps_index`, `substTyp_keeps_index`), so the reduct has an unclosed annotation. The buggy `getTyp` accepts only terms whose annotations are all closed in scope (`getTyp_annotClosed`), so the reduct's `getTyp 1000` is `none`. |
| FC as written | REFUTED (fuel) | `claim_FC_as_written_refuted` (`fc_as_written_refuted`, FC.lean, `decide`) | Witness `fcWitness 997` = `ΛX.(ΛY.λx:X.λy:deepArr 997.y)[Top]`, a clause-(2) member with a deep annotation grafted in. Sf types and steps it correctly, but `typeCheck`'s final `subCheck 1000` needs `n+4` fuel. `fcWitness 996` is a member and satisfies Pf (`fcWitness_996_Pf`), so the failure is fuel only. |
| FC modulo fuel | RESTRICTED | `claim_FC_mod_fuel` (`fc_mod_fuel`) | One line from `Lib.pstep_preserves_mod_fuel 40` (Sf is Impl). It holds for every input: `Valid` and `member` are unused, so b plays no role. |
| FC under a fuel hypothesis (optional) | RESTRICTED | `claim_FC_under_fuel` (`fc_under_fuel`) | Hypothesis `FuelSuffices x`: whenever Sf's reduct check succeeds at all large fuels, it succeeds at fuel 1000. This is exactly what `fcWitness 997` violates. The proof is again `Lib.pstep_preserves_mod_fuel`, and b plays no role. Without the hypothesis the claim is REFUTED (row above). |
| FS-step | REFUTED | `claim_FS_step_refuted` (`fs_step_refuted`, `decide`) | Witness `fsWitness` = `ΛA.ΛB.(ΛY.λz:B.z)[Top]`, 6 nodes (Valid, member false). Sb steps to `ΛA.ΛB.λz:A.z` (it keeps index 1), Sf to `ΛA.ΛB.λz:B.z`. Not trivial: the step calls `tsubst`. The 5-node shape `ΛX.(ΛY.λz:T.z)[A]` with `T` mentioning `X` is always a clause-(2) member (informal argument, not mechanized). |
| FS-checker | REFUTED | `claim_FS_checker_refuted` (`fs_checker_refuted`, `decide`) | Same witness: Sb's type is `∀A.∀B.A→A`, Sf's is `∀A.∀B.B→B`. Not trivial: `getTyp`'s `TApp` rule calls `tsubst`. `fsCheckerOnly` = `ΛT.ΛT.λx:0.(ΛT.x)[0]` refutes FS-checker on an input where FS-step holds (`fsCheckerOnly_facts`). |
| FS (conjunction) | REFUTED | `claim_FS_refuted` (`fs_refuted`) | Witness `fsWitness`. |
| FS quantified | sufficient footprint PROVED; exact footprint not found | `claim_FS_of_noTApp`, `claim_P_iff_Pf_of_noTApp`, `claim_noTApp_not_exact`, `claim_member_hasTApp` | See "FS quantification" below. |

## FS quantification

**Footprint r = `noTApp x.t`** (the term has no `TApp` node). This is a pure input condition, not a control-flow footprint.
- `fs_of_noTApp`: if `noTApp x.t` then `Sb x = Sf x`, i.e. the same step and the same input type. No `Valid` is needed.
- Factoring and reduct-side checker: on such inputs the reduct has no `TApp` either (`noTApp_pstep`), so Sb's and Sf's `typeCheck` agree on it (`typeCheck_eq_of_noTApp`). Hence `prop_SinglePreserve` is identical (`prop_eq_of_noTApp`) and `P x ↔ Pf x` (`P_iff_Pf_of_noTApp`). This lemma accounts for the checker differing between Sb and Sf.
- Not exact: `(ΛX.λz:X.z)[Top]` has a `TApp`, yet Sb and Sf agree on both conjuncts (`noTApp_not_exact`). The buggy `tsubst` agrees with the base one on `TVar y` at cutoff `x` exactly when `y = x` or `y = 0`.
- An exact footprint was not found. The checker's `TApp` rule substitutes into a type that the (buggy) checker computed itself from `getVar` shifts and earlier instantiations. The step substitutes into an already-stepped body. So any exact condition would replay `getTyp` / `pstep` along their recursion, i.e. it would be a control-flow footprint. I did not attempt one.
- How r relates to b: **b ⊆ ¬r** (`member_hasTApp`). Clause (2) has a `TApp` by its shape. For clause (1), without a `TApp` the buggy checker is the base checker, whose types are closed (`Lib.typed_of_getTyp`, `Lib.Typed.wf`). Splitting `¬r ∖ b`:
  - collateral change: `fsWitness`, where Sb ≠ Sf on both conjuncts but P holds (`fsWitness_P`; the step and the checker err consistently);
  - predicate incompleteness: `fsCheckerOnly`, where member is false and ¬P (only the checker differs; the "wrong but in-scope index" group (a) of OUTCOME.md);
  - unchanged: `noTApp_not_exact`'s witness.
- No completeness of b is claimed.

effort: BS 378 non-blank lines (BS.lean; includes about 15 lines, `typMentionsUnbound_eq`, reused by FS). FS (+ quant) 231 non-blank lines (FS.lean: witnesses about 30, footprint + factoring + b ⊆ ¬r about 200). FC 52. Bridge 73 (Bridge.lean: Sb = Impl for `tshift`, `shift`, `shiftTyp`, `subst`, `fromMaybe`, `getBound`, `getVar`, `wfTyp`, `wfEnv`, `subCheck`, `promoteTVar`). Claims.lean 46 (restatements).
BS/FS uses Lib?
- BS: yes, basic lemmas only: `Lib.sub_of_subCheck`, `Lib.Sub.wf`, `Lib.wfTyp_eq`, `Lib.wfEnv_evar`/`wfEnv_ebound`, `Lib.nb`, `Lib.tcl` (Rel/Env). No substitution or preservation theorems.
- FS: refutations by `decide` only. Footprint, factoring and `noTApp_pstep` use only definitions + bridge. `member_hasTApp` uses `Lib.typed_of_getTyp`, `Lib.Typed.wf`, `Lib.wfTyp_eq`.
- FC: `Lib.pstep_preserves_mod_fuel`, `Lib.typeCheck_eq_typeCheckN`, `Lib.FuelCounterexample.deepArr`.

axioms:
```
'SystemF.Claims.tsubst_tvar_flip.claim_BS' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tsubst_tvar_flip.claim_FC_as_written_refuted' depends on axioms: [propext]
'SystemF.Claims.tsubst_tvar_flip.claim_FC_mod_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tsubst_tvar_flip.claim_FC_under_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tsubst_tvar_flip.claim_FS_step_refuted' depends on axioms: [propext]
'SystemF.Claims.tsubst_tvar_flip.claim_FS_checker_refuted' depends on axioms: [propext]
'SystemF.Claims.tsubst_tvar_flip.claim_FS_refuted' depends on axioms: [propext]
'SystemF.Claims.tsubst_tvar_flip.claim_FS_of_noTApp' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tsubst_tvar_flip.claim_P_iff_Pf_of_noTApp' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tsubst_tvar_flip.claim_noTApp_not_exact' depends on axioms: [propext]
'SystemF.Claims.tsubst_tvar_flip.claim_member_hasTApp' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tsubst_tvar_flip.fsWitness_P' depends on axioms: [propext]
'SystemF.Claims.tsubst_tvar_flip.fsCheckerOnly_facts' depends on axioms: [propext]
'SystemF.Claims.tsubst_tvar_flip.fcWitness_996_Pf' depends on axioms: [propext]
```

what was hard:
- BS was easier than OUTCOME.md predicted, because the library already has `Sub.wf`. Once `subCheck` is bridged to `Impl.subCheck`, "a successful `subCheck` has closed sides" is free, and the fuel-joint induction is not needed.
- For clause (2), one lemma (`getTyp_annotClosed`) covers every annotation position: `Abs` types and `TAbs` bounds through the `wfEnv` check at `Var` leaves, `TApp` arguments through `subCheck`.
- The real friction was technical:
  - the overlapping `App (Abs _ _) _` / `App _ _` and `TApp (TAbs _ _) _` / `TApp _ _` patterns, handled with `pstep.eq_3` / `eq_6` and the non-`Abs` hypothesis, and with `Impl.pstep.induct` for the footprint;
  - generated `match` auxiliaries that differ between `Sb` and `Impl`, so the bridge proofs need `split` rather than `rfl`.
- The FS quantification is the weak part. The sound pure footprint (`noTApp`) is far from exact, and an exact one would be control-flow.
