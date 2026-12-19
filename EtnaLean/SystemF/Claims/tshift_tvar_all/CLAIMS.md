# SystemF/tshift_tvar_all claims

b: the closed term has one of three shapes. In each, a type variable bound *inside a type* gets
shifted while the term reduces or is type-checked.
- **(A)** A chain of λ/Λ binders contains `λx:∀<:u. 0`. After it come only λs, then a
  type-application redex `(Λ<:B. body)[S]` (optionally applied to one more `[r]`). Here `body` is a
  λ/Λ chain ending in `x` or `x [r]`, and the type that `x`'s quantified variable is compared
  against differs from `S` by head constructor alone (`headNotSub`).
- **(B)** Along a redex-free path there is a β-redex `(λ_. F) arg`. In `F` the β-variable occurs
  under k ≥ 1 Λs. In `arg` there is `Λ<:C. λy:0. y u` (or `y [T]`), and the bound at position
  k-1 (`usedBound`, chased through outer type-variable bounds) is `Top` or a `∀` (resp. `Top` or an
  arrow).
- **(C)** A chain of λ/Λ binders around `(Λ<:∀<:_.0. λy:0. y [r]) [∀<:_.0]`, with `r` `Top` or an
  arrow.

uses checker: **no**. `member` calls none of getTyp / typeCheck / subCheck / promoteTVar / getVar /
getBound / wf*.

mutation touches: **both**. `tshift c (TVar y) = TVar (1 + y)` ignores the cutoff, so it is
`bump 1` (+1 on every type variable, bound or free; `tshift_eq_bump`). The buggy `tshift` is
called:
- by the step: `shiftTyp` in `subst`'s `TAbs` case, `tshift 0` in `substTyp`'s `TAbs` case, and
  `tsubst`'s `All` case, hence `pstep`;
- by the checker: `getVar`, `getBound`, and `tsubst` in `getTyp`'s `TApp` case, hence `subCheck`,
  `promoteTVar`, `getTyp` and `typeCheck`.

Neither FS conjunct is trivial.

| claim | status | theorem | note |
|---|---|---|---|
| BS | **PROVED** | `claim_BS` (= `bug_soundness`, BS.lean) | Stronger than stated: on a valid member the buggy `typeCheck` rejects the buggy reduct **at every fuel**, so fuel plays no part. **A, C** give `Refuted .Empty t` (`famA_refuted`, `famC_refuted`, BSAC.lean): the reduct's type, at any fuel and in any environment with the same bounds, is never a `subCheck`-subtype of the input's. The binder context gives both types the same `Arr`/`All` prefix (`Refuted.abs`/`.tabs`). In A, the input reads `x` under `B` and `c` body Λs as `bump (c+1) (∀<:u.0)`, while the reduct (with `B` gone) reads it as `bump c (∀<:u.0)` (`body_refuted`). `subCheck` reaches `TVar c` (resp. `TVar (c-1)`) against a bump of `S`, follows that variable's bound, and `headNotSub` refutes it by head constructor (`subCheck_false_of_headNotSub`). **B** (`famB_bad`, BSB.lean): every `shiftTyp` that `subst` applies under the k Λs raises the copied annotation `λy:0` to `λy:k` (`RUse.shiftTyp`), and `shift` keeps it (`RUse.shift`). Off-path redexes may step (`ruse_red`). Then `promoteTVar` follows the bound of `k` exactly as b's `usedBound`/`chaseBound` do (`promoteTVar_usedBound`, `promoteTVar_chase`). It finds no arrow (resp. no `∀`), so the reduct has an untypable subterm, and `getTyp` is strict (`Reach.getTyp_isSome`). |
| FC as written | **REFUTED** (fuel) | `claim_FC_as_written_refuted` (`fcWitness`, FC.lean) | Fuel witness `λd:deepArr 999. λx:∀<:Top.0. (Λ<:Top. x) [∀<:Top.0]`: the checker's shortest ¬P member with `Lib.FuelCounterexample.deepArr 999` grafted onto an outer λ. `famA` passes over that λ, so b does not exclude it. Valid, a member, and `SpecSf.prop_SinglePreserve = some false`: Sf's final `subCheck 1000` must compare `deepArr 999` with itself at fuel 999. With `deepArr 998` it is `some true` (`fcWitnessN_998_prop_base`). All by `decide` (`maxRecDepth 200000`). No defect other than fuel. |
| FC modulo fuel | RESTRICTED | `claim_FC_mod_fuel` (= `fix_correctness_mod_fuel`) | Direct from `Lib.pstep_preserves_mod_fuel 40` (`Sf` exports `Impl`, so no bridge is needed). It holds for **every** input: `Valid` and `member` are unused, so b plays no role. |
| FC under a fuel hypothesis | RESTRICTED | `claim_FC_fuel_hyp` (= `fix_correctness_of_fuel_stable`) | Hypothesis: for Sf's reduct `t'` and the input type `ty`, `∀ n ≥ 1000, typeCheckN n .Empty t' ty = typeCheckN 1000 .Empty t' ty` (fuel 1000 already gives the final verdict). Then `Pf x` holds, for every input (b plays no role). Without the hypothesis it is REFUTED (row above). |
| FS-step | **REFUTED** | `claim_FS_step_refuted` (`fsStepWitness_facts`) | `(Λ<:Top. λx:(∀<:Top.1). x) [∀<:Top.0]` (4 term nodes). `tsubst`'s `All` case shifts `S = ∀<:Top.0` with the buggy `tshift 0`, which gives `∀<:Top.1`. Not a member (no family matches a top-level `TApp` with bound `Top`). Not trivial. It is a collateral change: P holds (`fsStepWitness_P`). |
| FS-checker | **REFUTED** | `claim_FS_checker_refuted` (`fsCheckerWitness_facts`) | `λx:(∀<:Top.0). Λ<:Top. x` (3 term nodes, no redex, so not a member). The buggy `getVar` shifts `x`'s type over the Λ to `∀<:Top.1`, while Sf keeps `∀<:Top.0`. Not trivial. |
| FS (conjunction) | **REFUTED** | `claim_FS_refuted` | By the FS-checker witness. By `#eval` (not a stated theorem), the FS-step witness's input types differ too. |
| FS quantified | RESTRICTED (clean one-sided condition + factoring; not exact) | `claim_FS_restricted`, `pair_eq_of_shiftSafe`, `prop_eq_of_shiftSafe`, `P_iff_Pf_of_shiftSafe`, `claim_member_not_shiftSafe`, `tshift_eq_iff`, `notExactWitness_facts`, `missWitness_facts`, `fsStepWitness_P`, `reductSideWitness_facts`, `reductSideWitness_verdicts` | See below. |

## FS quantified, in detail

- **Mutated helper, exactly** (`tshift_eq_iff`): `Sb.tshift c T = Sf.tshift c T ↔ tfa c T`, i.e.
  every type variable of `T` under `d` of `T`'s own quantifiers has index `≥ c + d`.
- **r = `shiftSafe t = typesTfa t && redexArgsTfa t`**. This is a pure input condition, with no
  simulation.
  - `typesTfa`: no type written in `t` (an annotation, a Λ bound, or a type argument) uses a
    variable bound by one of its own quantifiers.
  - `redexArgsTfa`: no β-redex argument `a` has a type that uses a Λ of `a` itself
    (`termTfa 0 a`).
  - **r ⇒ Sb x = Sf x** on the pair, for every input; neither `Valid` nor `¬b` is needed
    (`pair_eq_of_shiftSafe`).
    - Checker (`getTyp_agree`): under `typesTfa` and in environments of `tfa 0` types, the checker
      shifts only environment entries and quantifier bounds. The computed types keep the weaker
      invariant `bTfa` (every quantifier bound inside is `tfa 0`).
    - Step (`pstep_agree`): `subst`'s `shiftTyp 0` sees only stepped redex arguments, which keep
      `termTfa 0` (`termTfa_sfRed`). `substTyp`/`tsubst` shift only `tfa 0` type arguments.
- **Factoring lemma** (`prop_eq_of_shiftSafe`): under r,
  `SpecSb.prop_SinglePreserve x.t = SpecSf.prop_SinglePreserve x.t`, so `P x ↔ Pf x`. This covers
  the variant's own reduct check: Sf's step keeps `typesTfa` (`typesTfa_sfRed`), so `Sb.typeCheck`
  and `Sf.typeCheck` agree on the reduct.
- **b ⊆ ¬r** (`claim_member_not_shiftSafe`), family by family:
  - A writes `∀<:u. 0` (`typesTfa_of_famA`);
  - C writes the bound `∀<:_. 0` (`typesTfa_of_famC`);
  - B's redex argument contains `Λ<:c. λy:0. …`, so `termTfa 0 arg = false`
    (`redexArgsTfa_of_famB`).
- **r is not exact.** `notExactWitness = λx:∀<:Top.0. x` is in ¬r ∖ b, yet the pair agrees,
  because nothing is shifted. The buggy shift also can be masked:
  - `reductSideWitness` (below) shifts inside the reduct, but both verdicts are `some true`;
  - in general a shifted type only matters if `subCheck`/`promoteTVar` later reads the corrupted
    variable.

  So an exact footprint would have to replay `getVar`/`getBound`/`tsubst`/`subst` along the
  checker's and `pstep`'s recursion. That is a **control-flow footprint**, and none is claimed.
- **¬r ∖ b** contains each of these:
  - **predicate incompleteness**: `missWitness = λx:∀<:Top.0. (Λ<:Top. x [0→0]) [Top→Top]`
    (OUTCOME gap 2). It is valid, not a member, and ¬P. The steps agree; the input's checker type
    differs.
  - **collateral change**: `fsStepWitness`, where the step differs (proved; by `#eval` the checker type differs too) and P holds.
  - **agreement**: `notExactWitness`.
- **Reduct-side checker differences** (`reductSideWitness_facts`):
  `λx:∀<:Top.0. (λg:Top. Λ<:Top. g) x`.
  - It is valid and not a member.
  - The pair agrees: the same reduct `λx. Λ<:Top. x` and the same input type.
  - On the reduct, `Sb.getTyp 1000` and `Sf.getTyp 1000` differ (the shift over the Λ).
  - Both verdicts are `some true` (`reductSideWitness_verdicts`), so the difference is masked here.
  - Under r there is no reduct-side difference (factoring lemma).

## Effort

Line counts are for whole files, including doc comments and blank lines.

- **BS: 1112 lines (1006 non-blank).**
  - `Basic.lean` 253: buggy `tshift = bump 1`, `getBound_eq`, `getVar` equations, `getTyp`
    inversion, the `pstep`/`red` equations, `subCheck_false_of_headNotSub`. FS also reuses its
    `pstep` equations.
  - `BSAC.lean` 396: families A and C.
  - `BSB.lean` 432: family B.
  - `BS.lean` 31.
- **FS (+ quantification): 913 lines.**
  - `FSAgree.lean` 731: the `tfa` machinery, `tshift_eq_iff`, step and checker agreement under r,
    and factoring.
  - `FS.lean` 182: about 25 lines of FS-step/FS-checker witnesses; the rest is footprint
    witnesses and b ⊆ ¬r.

  Of this, about 35 lines are unconditional Sb ↔ Sf equalities (`shift_eq`, `getBound_isSome`,
  `wfTyp_eq`, `wfEnv_eq`).
- **Bridge: 0 lines.** `Sf` exports `Impl`, so the Lib theorems apply as they are.
- **FC: 71 lines** (`FC.lean`). `Claims.lean` (restatements) is 62 lines and `Axioms.lean` 20.

**BS/FS uses Lib?**
- **BS: no.** It uses only the buggy definitions and its own lemmas, and no metatheory.
- **FS: no.** It uses only the `Impl`/`Sb` definitions, `Impl.pstep.eq_N`, and its own lemmas;
  no Lib import.
- **FC: yes.** It uses `Lib.pstep_preserves_mod_fuel`, `Lib.typeCheckN`,
  `Lib.typeCheck_eq_typeCheckN` and `Lib.FuelCounterexample.deepArr`.

## Axioms

From `lake lean EtnaLean/SystemF/Claims/tshift_tvar_all/Axioms.lean`:
```
'SystemF.Claims.tshift_tvar_all.claim_BS' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tshift_tvar_all.claim_FC_as_written_refuted' depends on axioms: [propext]
'SystemF.Claims.tshift_tvar_all.fcWitnessN_998_prop_base' depends on axioms: [propext]
'SystemF.Claims.tshift_tvar_all.claim_FC_mod_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tshift_tvar_all.claim_FC_fuel_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tshift_tvar_all.claim_FS_step_refuted' depends on axioms: [propext]
'SystemF.Claims.tshift_tvar_all.claim_FS_checker_refuted' depends on axioms: [propext]
'SystemF.Claims.tshift_tvar_all.claim_FS_refuted' depends on axioms: [propext]
'SystemF.Claims.tshift_tvar_all.claim_FS_restricted' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tshift_tvar_all.claim_member_not_shiftSafe' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tshift_tvar_all.tshift_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tshift_tvar_all.prop_eq_of_shiftSafe' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tshift_tvar_all.fsStepWitness_P' depends on axioms: [propext]
'SystemF.Claims.tshift_tvar_all.notExactWitness_facts' depends on axioms: [propext]
'SystemF.Claims.tshift_tvar_all.missWitness_facts' depends on axioms: [propext]
'SystemF.Claims.tshift_tvar_all.reductSideWitness_facts' depends on axioms: [propext]
'SystemF.Claims.tshift_tvar_all.reductSideWitness_verdicts' depends on axioms: [propext]
```

## What was hard

- **BS, family B: index bookkeeping.**
  - The substituted copy of the argument is reached through an interleaving of `shift`s and
    `shiftTyp`s. The invariant `RUse m k fo ap` carries the current annotation `TVar m` and the
    copy's own Λ bounds `ap`; `shiftTyp` bumps both, and b's head tests survive the bump.
  - The used bound has to be matched against `promoteTVar`'s chase. Here `getBound e i` is
    `bump (i+1)` of the `i`-th bound (`getBound_eq`), so a `TVar j` bound at position `i` leads
    exactly to `chaseBound`'s next index `i+1+j`.
  - Off-path redexes may turn a non-redex `App` of the input into a redex of the reduct. The
    reduct-side path (`Reach`/`RUse`) therefore allows any node, and only the input side needs
    b's "no redex" conditions.
- **BS, family A: one invariant over three environments.** These are the input's, the reduct's,
  and `subCheck`'s, which collects the input type's substituted Λ bounds. `body_refuted` carries
  `getVar e1 n = bump (c+1) X` and `getVar e2 n = bump c X`, plus the position `c-1` of the first
  body Λ's substituted bound in `subCheck`'s environment.
- **FS: the checker-agreement invariant.**
  - The first attempt asked every computed type to be `tfa 0`. That fails: `Λ<:A. λx:X. x` has
    type `∀<:A. 0→0`, whose body uses its own quantifier.
  - The fix was to notice that the checker only shifts environment entries, i.e. annotations and
    quantifier bounds. So computed types need only `bTfa` (all inner bounds `tfa 0`), which
    `tsubst` and `promoteTVar` preserve.
- **No exact footprint.** Whether a buggy shift matters depends on whether `subCheck`/
  `promoteTVar` later reads the corrupted variable, so exactness needs a control-flow replay.
- **Fuel.** It never mattered for BS (the reduct is rejected at all fuels). For FC as written it
  is the only defect.
