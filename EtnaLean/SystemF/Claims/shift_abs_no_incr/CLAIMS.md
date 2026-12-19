# SystemF/shift_abs_no_incr claims
b: the input contains a λ-redex `App (Abs A body) arg` that is not inside a type redex or inside the argument of another λ-redex (it may be inside the body of another λ-redex), such that (1) `body` uses the redex variable under at least one of its own term binders, on a path that enters no redex; (2) `arg` contains `App (Var y) _` or `TApp (Var y) _` with `Var y` bound by an `Abs` inside `arg`, on a path that enters no redex; (3) every binder that could capture that variable is "unusable" for that use: the `Abs` binders of `arg` outside `y`'s binder and the `Abs` binders of `body` above the use from (1). Unusable means `promoteTVar 40` of the annotation, in the input's own environment at that binder, succeeds with a non-arrow (for `App`) or a non-∀ (for `TApp`). uses checker: yes (`promoteTVar` only, on binder annotations of the input, in environments built from the input's own binders starting at `.Empty`).
mutation touches: step only (`shift`, `Abs` case: the cutoff is not incremented). `shift` is called only by `subst`, so `subst` and `pstep` change. The checker (`getVar`, `getBound`, `wf*`, `promoteTVar`, `subCheck`, `getTyp`, `typeCheck`) never calls `shift` and is the same function as the base checker (`Bridge.getTyp_eq`, `Bridge.typeCheck_eq`, …).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.bug_soundness`) | For every valid member, the buggy reduct has `getTyp 1000 = none`, so `P` is `some false`. |
| FC as written | REFUTED (fuel) | `fc_refuted` | Witness `fcWitness 999` = `λx:deepArr 999. (λa:⊤. λb:⊤. a) (λf:⊤→⊤. f f)`. It is valid, a member, and the base reduct's `typeCheck` (fuel 1000) runs out comparing `deepArr 999` with itself. `fcWitness_998_Pf`: at size 998 the same member satisfies Pf. Checked by `decide` with `maxRecDepth 200000`. |
| FC modulo fuel | RESTRICTED | `fc_mod_fuel` | Direct from `Lib.pstep_preserves_mod_fuel 40` (Sf exports Impl, so no bridge is needed). It holds for every well-typed input, so b plays no role. |
| FC under a fuel hypothesis (optional) | not attempted | — | — |
| FS-step | REFUTED | `fs_step_refuted` (`FS.fsStepWitness_refutes`) | Witness `(λa:⊤. λb:⊤. a) (λz:⊤. z)` (6 nodes, the minimum for this bug). It is valid and not a member. Buggy step: `λb:⊤. λz:⊤. b`; base step: `λb:⊤. λz:⊤. z`. P and Pf both hold on it (`FS.fsStepWitness_P`), so this is a collateral change. Not trivial. |
| FS-checker | PROVED (trivial) | `fs_checker` (`FS.fs_checker`) | Holds for **every** input because the checker never calls `shift`. Not evidence about b. |
| FS (conjunction) | REFUTED | `fs_refuted` | Refuted through the step conjunct (same witness). |
| FS quantified | RESTRICTED (sufficient footprint, pure input condition) | `fs_restricted`, `member_outside_footprint`, `P_factors`, `FS.notExactWitness_agrees`, `FS.gapWitness_incomplete` | See below. |

**FS quantified, in detail:**

- **Projection α = `pstep`, with a factoring lemma.** `P_factors` shows that P and Pf are the same function `Holds (verdict t ·)` of the step result. The reason is that `Sb.getTyp = Sf.getTyp` and `Sb.typeCheck = Sf.typeCheck`. So the composite (step, checker) differs only through `pstep`, and there are **no reduct-side checker differences**.
- **Footprint r = `argsAbsClosed`.** r says that the argument of every λ-redex of the input uses none of its own `Abs`-bound variables. It is a pure syntactic input condition, not a control-flow footprint.
  - `fs_restricted`: if r holds, the step and the checker both agree.
  - The proof goes through these lemmas: on such terms the buggy `shift 0` is the base `shift` (`FS.shift_eq_of_absClosedAt`); so `subst` agrees (`FS.subst_eq_of_absClosed`); and the base step preserves the property (`FS.absClosedAt_stepOrF`).
- **Relation to b:**
  - **b ⊆ ¬r** (`member_outside_footprint`): every member's capturing redex has an argument that uses a variable it binds itself.
  - **¬r ∖ b is nonempty in two ways:**
    - **Collateral change:** `fsStepWitness` is outside r and outside b, its step differs, and P holds.
    - **Predicate incompleteness:** OUTCOME gap (a), `ΛX<:⊤. (λf:X→X. λb:⊤. f) (λz:X. z)`, is valid, outside r and outside b, and fails P (`FS.gapWitness_incomplete`).
- **r is sufficient, not exact.** `(λa:⊤. a) (λz:⊤. z)` is outside r, but both steps agree on it (`FS.notExactWitness_agrees`), because the body uses its variable under no binder.
  - Exactly when the steps differ: some redex fired by `pstep` has a stepped body that uses its variable under at least one `Abs`, and a stepped argument that has a locally bound variable.
  - That condition is about the *stepped* subterms, so it would be a **control-flow footprint**. It was not proved.

effort: BS 848 lines (`BS.lean`, including docs). FS plus quantification 474 lines (`FS.lean`), plus 84 lines of claim statements (`Claims.lean`). Bridge 91 lines (`Bridge.lean`). Neither BS nor FS uses the `Lib` metatheory (no Preserve, Subst, SubTrans or weakening theorems). They use only the definitions and basic `Lib` lemmas:
- BS: `Lib.promote_of_promoteTVar` (Rel); `getBound_ebound_succ`, `getVar_ebound`, `getVar_evar_zero` (Env); `tshift_tvar`, `tshift_tshift` (Typ); the `shiftTyp_*` equation lemmas (Shift).
- FS: the `shift_*` and `subst_*` equation lemmas (Shift, Subst).
- FC modulo fuel is the only claim that uses the `Lib` preservation theorem (`pstep_preserves_mod_fuel`).

axioms:
```
'SystemF.Claims.shift_abs_no_incr.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.shift_abs_no_incr.fc_refuted' depends on axioms: [propext]
'SystemF.Claims.shift_abs_no_incr.fcWitness_998_Pf' depends on axioms: [propext]
'SystemF.Claims.shift_abs_no_incr.fc_mod_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.shift_abs_no_incr.fs_checker' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.shift_abs_no_incr.fs_step_refuted' depends on axioms: [propext]
'SystemF.Claims.shift_abs_no_incr.fs_refuted' depends on axioms: [propext]
'SystemF.Claims.shift_abs_no_incr.fs_restricted' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.shift_abs_no_incr.member_outside_footprint' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.shift_abs_no_incr.P_factors' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.shift_abs_no_incr.FS.fsStepWitness_P' depends on axioms: [propext]
'SystemF.Claims.shift_abs_no_incr.FS.fsStepWitness_outside_footprint' depends on axioms: [propext]
'SystemF.Claims.shift_abs_no_incr.FS.gapWitness_incomplete' depends on axioms: [propext]
'SystemF.Claims.shift_abs_no_incr.FS.notExactWitness_agrees' depends on axioms: [propext]
```

what was hard: finding a BS invariant that survives the reduct's environment changes:
- the removed λ binder;
- the outer λ-redexes whose bodies contain the capturing redex;
- the body's `TAbs` binders that the argument copy is `shiftTyp`ed under.

The solution was to state everything over the bound function `g = getBound e` instead of the environment. Term bindings leave `g` unchanged, so the removed binders cost nothing.

- `Chain g S R` is `promoteTVar` without fuel or well-formedness. `NoUsable` (every chain end is unusable) moves along type-binding insertions (`Ins`) by un-shifting chains (`Chain.unshift`). This avoids having to recover well-formedness of intermediate environments.
- The reduct-side predicates are env-free path predicates:
  - `UsesAt`: an applied variable at a given binder distance.
  - `BadIn`: an unusable binder whose variable is applied.
  - `BodyUse` and `ArgUse`: the stepped body and the argument copy. `ArgUse` counts how often the buggy `shift` has incremented the copy.
- `BadIn` implies `getTyp = none` (`getTyp_none_of_badIn`), and `BadIn` is kept by any later `subst` (`BadIn.of_subst`), which handles the outer redexes.
- `ArgUse.capture` turns "shifted at least once" into capture by either an unusable binder of the copy or a binder of the body.

The FC fuel witness and the FS witnesses were straightforward `decide` checks.
