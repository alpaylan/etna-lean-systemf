# SystemF/tshift_all_no_incr claims
b: the closed term is a spine of binders λ/Λ that ends in a type redex `(Λ<:B. body) [τ]` (or `(Λ<:B. x) [τ] [σ]`). The body hands back a term variable `x` annotated `∀X<:S. X`, bound by a spine λ with no spine Λ between it and the redex. There are three shapes: (R1) `body` is a λ/Λ chain ending in `x` or `x [σ]`; (R2) `(Λ<:B. x) [τ] [σ]`; (R3) `(Λ<:(∀X<:S.X). λ:X'. x' [σ]) [τ]` with `τ = ∀Y<:S'. Y`. A "deciding type" taken from the input must `clash` with `τ` (in R2, `σ` with `τ`). A spine type variable stands for its spine bound, unless `τ` is that same variable. `clash` is a constructor-only "never a subtype" test. uses checker: no.

mutation touches: both. Only `tshift` changes: its `All` case does not raise the cutoff for the body (`All (tshift x a) (tshift x b)`). The step reaches it through `substTyp` (`TAbs` case), `tsubst` (`All` case) and `shiftTyp` (inside `subst`). The checker reaches it through `getVar` (each `EBound`), `getBound`, and `tsubst` in `getTyp`'s `TApp` rule; `wf*`, `subCheck` and `promoteTVar` reach it via `getBound`. Neither FS conjunct is trivial. No Sb = Impl bridge exists for any definition that calls `tshift`. Only `shift` and `fromMaybe` are bridged unconditionally (`FS.lean`).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `claim_BS` (`bs`, BS.lean) | Proved for every valid member, at every fuel, over Sb's step and both of Sb's checker calls. See "BS proof" below. No `Lib` theorem is used. |
| FC as written | REFUTED (fuel) | `claim_FC_as_written_refuted` (`fc_as_written_refuted`, FC.lean, `decide`) | Witness `fcWitness 999` = `λz:deepArr 999. λx:(∀X. X). (ΛY. x) [⊤→⊤]`, an R1 member (`fcWitness_member`) with a deep spine annotation grafted in. Sf types and steps it correctly, but `typeCheck`'s final `subCheck 1000` runs out of fuel on `deepArr 999`. `fcWitness 998` is a member and satisfies Pf (`fcWitness_998_Pf`), so the failure is fuel only. |
| FC modulo fuel | RESTRICTED | `claim_FC_mod_fuel` (`fc_mod_fuel`) | One line from `Lib.pstep_preserves_mod_fuel 40` (Sf is Impl). It holds for every input: `Valid` and `member` are unused, so b plays no role. |
| FC under a fuel hypothesis (optional) | RESTRICTED | `claim_FC_under_fuel` (`fc_under_fuel`) | Hypothesis `FuelSuffices x`: if Sf's reduct check succeeds at all large fuels, it succeeds at fuel 1000. This is exactly what `fcWitness 999` violates. The proof is `Lib.pstep_preserves_mod_fuel`, and b plays no role. Without the hypothesis the claim is REFUTED (row above). |
| FS-step | REFUTED | `claim_FS_step_refuted` (`fs_step_refuted`, `decide`) | Witness `fsWitness` = `(ΛX. λy:(∀Z. X). y) [∀W. W]`, 4 term nodes (Valid, member false). `substTyp` shifts `∀W. W` under `∀Z`, and the buggy shift also raises the bound `W`: Sb gives `λy:∀Z.∀W.TVar 1. y`, Sf gives `λy:∀Z.∀W.TVar 0. y`. Not trivial. |
| FS-checker | REFUTED | `claim_FS_checker_refuted` (`fs_checker_refuted`, `decide`) | Same witness. Not trivial. `fsCheckerOnly` = `λx:(∀Y. Y). ΛT. x` refutes FS-checker on an input where FS-step holds: there is no redex, yet Sb's type is `(∀Y.Y) → ∀T.∀Y.TVar 1` (`fsCheckerOnly_facts`). |
| FS (conjunction) | REFUTED | `claim_FS_refuted` (`fs_refuted`) | Witness `fsWitness`. |
| FS quantified | sufficient footprint PROVED; exact footprint not found | `claim_FS_of_annotFree`, `claim_P_iff_Pf_of_annotFree`, `claim_annotFree_not_exact`, `claim_member_not_annotFree` | See "FS quantification" below. |

## BS proof (Shape.lean, Chain.lean, BS.lean)

- **The clash lemma.** `Ren t t'` renames type variables to type variables. `Inst t t'` replaces them by arbitrary types. The buggy `tshift` is a `Ren` and every `tsubst` is an `Inst`. `subCheck_false_of_clash` shows that `clash tR s t` makes `subCheck g D s' t' = false` for every fuel `g`, every environment `D`, and all images (`Inst` on the flexible side, `Ren` on the rigid side). The proof is by induction on the fuel.
- **Resolving the deciding type.** `finish` handles the left side `L` against `shN m τ`, where `shN m` is the buggy `tshift 0` iterated `m` times and raises every variable, bound or not. `L` is either an `Inst`-image of the deciding type, or the spine variable `n + m`. In the second case, `τ ≠ TVar n` rules out the reflexive rule, and `getBound` returns a `Ren`-image of the spine bound (`BndInvAt`). `finish_hyp` reads these facts off `decidingType`.
- **The spine.** `spine` goes through `Abs` / `TAbs` binder by binder: `pstep`, `getTyp` and `subCheck` all go through the binder. Invariants: `VarInv` (term binders since the last Λ, unshifted) and `BndInvAt 0` (spine bounds). The reduct is always some term, since the leaf is a type redex.
- **The leaves.**
  - R1 (`leaf_selfVarRedex`): the chain is decomposed into a list (`binderChain_spec`, `wrapT` / `wrapY` / `substCh`). Key identity: `shN n (∀X<:S. X) = ∀X<:shN n S. TVar n`. With k Λs in the chain:
    - end `x`: the input gets `∀X<:S₂. shN (k+1) τ` and the reduct `∀X<:shN k S. TVar k`. The bound of `TVar k` is `S₂` shifted if `k = 0`, and otherwise the chain's outermost bound after substitution and shifting.
    - end `x [σ]`: the input gets `shN k τ`. The reduct gets `tsubst σ 0 τ` if `k = 0`, and `TVar (k-1)` otherwise.
  - R3 (`leaf_selfBoundRedex`): `τ → tsubst σ 0 τ` against `τ → τ`.
  - R2 (`leaf_twoTApp`): `σ` against `tsubst (shN 1 τ) 0 σ`. This is `clash false`, with `σ` rigid.

## FS quantification

**Footprint r = `annotFree x.t`**: no annotation (an `Abs` type, a `TAbs` bound or a `TApp` argument) contains an `All`. This is a pure input condition, not a control-flow footprint.
- `fs_of_annotFree`: if `annotFree x.t` then `Sb x = Sf x`, i.e. the same step and the same input type. No `Valid` is needed.
- Why it holds: the two `tshift`s agree on `All`-free types (`tshift_eq_of_allFree`). `tsubst` agrees whenever the substituted type is `All`-free (`tsubst_eq_of_allFree`). The checker only ever shifts annotations. Every `All` it builds has an `All`-free bound (`goodTyp`), and its environments hold only `All`-free entries (`envFree`). So `getVar`, `getBound`, `wf*`, `subCheck`, `promoteTVar` and `getTyp` agree (`getTyp_eq_of_annotFree`), and `pstep` agrees too (`pstep_eq_of_annotFree`).
- Factoring and the reduct-side checker: the reduct of an `annotFree` term is `annotFree` (`annotFree_pstep`), so Sb's and Sf's `typeCheck` agree on it (`typeCheck_eq_of_annotFree`). Hence `prop_SinglePreserve` is identical (`prop_eq_of_annotFree`) and `P x ↔ Pf x` (`P_iff_Pf_of_annotFree`). This accounts for the checker differing between Sb and Sf on the reduct.
- Not exact: `λx:(∀<:⊤. ⊤). x` has an `All` annotation, yet Sb and Sf agree on both conjuncts (`annotFree_not_exact`). The buggy `tshift x (All a b)` differs from the base one only when `b` has a variable at index `x` (relative). An exact condition would depend on the indices at which the checker and the step shift the types they build, i.e. it would replay `getTyp` / `pstep` (a control-flow footprint). I did not attempt one.
- How r relates to b: **b ⊆ ¬r** (`member_not_annotFree`). Every hit names a spine variable annotated `∀X<:S. X`, or has the redex bound `∀X<:S. X`. Splitting `¬r ∖ b`:
  - collateral change: `fsWitness`, where Sb ≠ Sf on both conjuncts but P holds (`fsWitness_P`; the step and the checker err consistently). Also `fsCheckerOnly`, where the checker differs and P holds vacuously because there is no redex.
  - predicate incompleteness: `missWitness` = `λx:(∀Y. Y). (ΛX. x [X→X]) [⊤→⊤]`, which is not a member and has ¬P (`missWitness_facts`; OUTCOME.md gap (iii)).
  - unchanged: `annotFree_not_exact`'s witness.
- No completeness of b is claimed.

effort: BS 865 non-blank lines (Shape.lean 225: `Ren`/`Inst`, `shN`, the clash lemma, `finish`; Chain.lean 272: chain lists and inversions of the buggy `getTyp`; BS.lean 368: the leaves, the spine, `bs`). FS (+ quant) 570 non-blank lines (FS.lean: witnesses 55; `annotFree` footprint, agreement and factoring 451; b ⊆ ¬r 64). FC 60. Bridge 0 dedicated lines: Sf is Impl (exported), and Sb differs from Impl on everything that calls `tshift`. FS.lean has the unconditional `shift_eq` and `fromMaybe_eq` (about 8 lines) and the conditional agreement lemmas, which are counted under FS. Claims.lean 48 (restatements).
BS/FS uses Lib?
- BS: no. Only the definitions of Sb and Pred, plus Lean core lemmas.
- FS: no. The refutations are by `decide`; the footprint, factoring and b ⊆ ¬r use only the definitions of Sb / Impl.
- FC: yes: `Lib.pstep_preserves_mod_fuel`, `Lib.typeCheck_eq_typeCheckN`, `Lib.FuelCounterexample.deepArr`.

axioms:
```
'SystemF.Claims.tshift_all_no_incr.claim_BS' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tshift_all_no_incr.claim_FC_as_written_refuted' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.tshift_all_no_incr.claim_FC_mod_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tshift_all_no_incr.claim_FC_under_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tshift_all_no_incr.claim_FS_step_refuted' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.tshift_all_no_incr.claim_FS_checker_refuted' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.tshift_all_no_incr.claim_FS_refuted' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.tshift_all_no_incr.claim_FS_of_annotFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tshift_all_no_incr.claim_P_iff_Pf_of_annotFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.tshift_all_no_incr.claim_annotFree_not_exact' depends on axioms: [propext]
'SystemF.Claims.tshift_all_no_incr.claim_member_not_annotFree' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.tshift_all_no_incr.fsWitness_P' depends on axioms: [propext]
'SystemF.Claims.tshift_all_no_incr.fsCheckerOnly_facts' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.tshift_all_no_incr.missWitness_facts' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.tshift_all_no_incr.fcWitness_998_Pf' depends on axioms: [propext, Quot.sound]
```

what was hard:
- BS was much shorter than OUTCOME.md predicted, because of one abstraction: every failing comparison is "an image of the deciding type (or a spine variable whose bound is it) against `shN m τ`". Three pieces cover it:
  - `Ren` / `Inst` replace OUTCOME's "shift/substitution invariance of `clash`";
  - `finish` covers the `decidingType` index arithmetic and the reflexive-`TVar` guard;
  - `shN n (∀X<:S. X) = ∀X<:shN n S. TVar n` is the iterated buggy shift.
  Two facts simplified things further: the subtyping environment only ever holds `EBound` entries, and reasoning only from `getTyp … = some _` avoids computing the reduct's type when the checker fails.
- `decide` cannot evaluate `member` on terms that reach `clash` (`clash` uses `termination_by`, i.e. well-founded recursion). Those `member` facts are proved by `simp` with the blind helpers' equations (`fcWitness_member`, `missWitness_facts`).
- The FS footprint has to account for the checker building `All` types from `TAbs`. `allFree` alone is not invariant; the invariant is `goodTyp` (every `All` has an `All`-free bound) together with `envFree`.
- Generated `match` auxiliaries differ between Sb and Impl, so the agreement proofs case-split on `getBound` / `getTyp` results instead of using `rfl`.
