# SystemF/tshift_tvar_no_incr claims
b: the input is an outer spine of `Abs`/`TAbs` binders around a single type redex `TApp (TAbs B body) S`. Its `body` is an inner spine of binders that ends in a use of a term variable `x`: `Var j`, `App (Var j) u` with `u` redex-free, or `TApp (Var j) ty`. The buggy checker reads annotations and bounds literally, without shifting them across type binders. b holds when one type-variable leaf of the type that the use returns has two properties:
- it is read as a different binder than the one it was written for (the cases are (a) `X`, or (b) an outer variable, written inside the body under fewer inner `TAbs` than the use; (c) a leaf written in the outer spine and read as `X` or as the wrong outer binder);
- at that leaf's polarity, the written meaning and the checker's reading cannot be subtypes of each other. Either `S` is not a type variable, or the relevant bound is not a variable and its head constructor clashes.

Two more cases count: the leaf comes from an inner type variable's bound when `x`'s type is that variable; or `x : X` is applied and used under a further `TAbs`, so the reduct gives it type `S`, which cannot be applied that way.

uses checker: no. No checker functions are called; b only classifies the leaves of the input's own annotations, bounds and `S`.

mutation touches: both. Only `tshift`'s `TVar` branch changes: it returns `TVar y` and never increments it, so the buggy `tshift` is the identity (`tshift_id`).
- Step: `tsubst` (its `All` case shifts the argument), `substTyp` (`TAbs` case), `shiftTyp`, and through it `subst` (`TAbs` case). Hence `pstep` at type β-redexes, and at β-redexes whose body has a `TAbs`.
- Checker: `getVar`, `getBound`, `tsubst` (in `getTyp`'s `TApp` clause), and through them `promoteTVar`, `subCheck`, `getTyp` and `typeCheck`.
- Unchanged: `shift`. `wfTyp` and `wfEnv` are also the same functions, because they only ask whether a bound exists (`wfTyp_agree`, `wfEnv_agree`).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `BS` (`bug_soundness`, BS.lean + Leaf.lean) | Follows b's recursion; details below the table. |
| FC as written | REFUTED | `FC_refuted` (`fix_correctness_refuted`, FC.lean) | Fuel witness `fcWitness = λz:deepArr 999. (ΛX<:Top. λx:X. ΛY<:Top. x) [Top]`: the blind report's shortest ¬P input with a deep outer annotation grafted on. It is a valid member, and Sf's final `subCheck 1000` compares `deepArr 999 <: deepArr 999` at fuel 999, giving `some false`. With `deepArr 998` the result is `some true` (`fcWitnessN_998_prop_base`). All checked by `decide`. |
| FC modulo fuel | RESTRICTED | `FC_mod_fuel` (`fix_correctness_mod_fuel`) | Follows from `Lib.pstep_preserves_mod_fuel 40`. No bridge is needed because Sf exports Impl. b plays no role: the statement holds for every input, and `Valid` and `member` are unused. |
| FC under a fuel hypothesis (optional) | RESTRICTED | `FC_fuel_saturated` (`fix_correctness_fuel_saturated`) | Hypothesis: for the reduct, `Lib.typeCheckN n .Empty t' ty = Lib.typeCheckN 1000 .Empty t' ty` for every `n ≥ 1000`, i.e. fuel 1000 already gives the limit verdict. This excludes exactly the fuel failures (`fcWitness` violates it). Then Pf holds, from `Lib.pstep_preserves_mod_fuel` at `max N 1000`. b plays no role. |
| FS-step | REFUTED | `FS_step_refuted` (`fs_step_refuted`) | Witness: `ΛX<:Top. (ΛY<:Top. λx:(∀Z<:Top. X). x) [X]` (5 term nodes). Sb's reduct has the annotation `∀Z<:Top. Z`; Sf's has `∀Z<:Top. X`. Not trivial. |
| FS-checker | REFUTED | `FS_checker_refuted` (`fs_checker_refuted`) | Witness: `ΛX<:Top. λx:X. ΛY<:Top. x` (4 term nodes, no redex). Sb gives `∀X. X → ∀Y. Y`; Sf gives `∀X. X → ∀Y. X`. Not trivial. |
| FS (conjunction) | REFUTED | `FS_refuted` (`fs_refuted`) | By the FS-checker witness. |
| FS quantified | RESTRICTED (clean sufficient condition with a full factoring lemma; not an exact footprint) | `FS_restricted`, `fs_of_annotsGood`, `prop_eq_of_annotsGood`, `P_iff_Pf_of_annotsGood`, `member_sub_annotsBad`, `annotsClosed_not_enough`, `agree_witness`, `miss_witness`, `reduct_side_witness`, `collateral_witness` | Details below the table. |

BS, in detail. The proof follows b's recursion (`spine_fails`, `body_fails`):
- **Step.** The step reduces only the redex (`pstep_none_of_bodyFails`).
- **Skeleton.** The input's type is the outer spine over `tsubst Tb 0 S`. The reduct's type has the same outer and inner skeleton, so the final `subCheck` is a conjunction that reaches the use, at any fuel.
- **Environment.** There, the subtyping environment matches b's list `ib ++ ob` up to head constructors (`BndAgree`).
- **Leaf maps.** At the use, the buggy `tsubst` is a leaf map `lmap (sl k S)` (`tsubst_eq_lmap`). The reduct's type and the input's type are two leaf maps of the same type: substituted at the declaration depth `d`, or kept, against substituted at the use depth `m`.
- **The failing leaf.** b's failing leaf makes their comparison false (`subCheck_lmap_false`, `inner_leaf`, `outer_leaf`, `outside_leaf`, `fails_inner`, `fails_outer`, `fails_inner_tapp`, `fails_outer_tapp`). Otherwise, in the `sCannotBeUsed` case, the reduct does not type-check at all.

FS quantified, in detail:
- **r = `annotsGood t`.** Every type annotation (`Abs`/`TAbs` annotations, `TApp` arguments) is a closed type (`Lib.tcl 0`), and every quantifier bound inside it is closed too (`goodTyp`). This is a pure input condition, with no simulation.
  - `Valid x → r x → Sb x = Sf x` on the pair (`fs_of_annotsGood`; `Valid` and ¬b are not needed). Proof: under r, the base code's `tshift` never meets a free variable. `pstep_agree` covers the step (`substTyp` and `shiftTyp` are identities). `getTyp_agree` covers the checker: in a good environment `getVar`, `getBound`, `promoteTVar` and `subCheck` agree, and every computed type is good.
  - **Factoring lemma** (`prop_eq_of_annotsGood`): under r, `SpecSb.prop_SinglePreserve x.t = Spec.prop_SinglePreserve x.t`, so `P x ↔ Pf x`. It accounts for the variant's own reduct checker: the step keeps r, and the two `typeCheck`s agree on r-terms checked against good types (`typeCheck_agree`).
  - **b ⊆ ¬r** (`member_sub_annotsBad`): every leaf b marks names a binder outside its type, so the used variable's annotation is open (`useFails_closed`, `spineFails_closed`).
  - **The bound condition is needed** (`annotsClosed_not_enough`). Witness: `λf:(∀X∀Y∀Z<:X. Z). (λg:(∀X∀Y∀Z<:X. Y). g) f`. All its annotations are closed, yet Sb accepts it (it reads `Z`'s bound `X` as `Y`) and Sf rejects it.
  - **r is not exact** (`agree_witness`): `ΛX<:Top. λx:X. x` violates r, but the pair agrees.
  - **¬r ∖ b, predicate incompleteness:**
    - `miss_witness`, the blind report's in-shape miss `ΛX<:Top→Top. λx:X. (ΛY<:Top. x) [Top→X]`: valid, not a member, ¬P, and the pair differs.
    - `reduct_side_witness`: `ΛX<:Top. λx:X. ΛY<:X. (ΛZ<:Top. x) [Y]`. It is valid and not a member, and the pair agrees (same step, same type `∀X. X → ∀Y<:X. X`). Yet ¬P and Pf: on the common reduct `ΛX<:Top. λx:X. ΛY<:X. x`, `Sb.typeCheck = false` and `Sf.typeCheck = true`.
  - **¬r ∖ b, collateral change** (`collateral_witness = fsStepWitness`): valid, not a member, P and Pf hold, yet both the step and the checker differ.
  - **Reduct-side checker differences.** `reduct_side_witness` shows agreement of the pair does not give P ↔ Pf. So α = the pair has no factoring lemma on ¬b, and the factoring lemma above needs r on the reduct too, which it proves.
  - **No exact footprint is claimed.** One over the pair would have to replay the checker's `getVar`/`getBound` reads along its recursion, i.e. a **control-flow footprint**, and it would still not factor P (`reduct_side_witness`).

effort (non-blank lines, doc comments included):
- **BS:** 931 lines. Leaf.lean has 365 (`tshift_id`, leaf maps, `BndAgree`, the leaf cases and the four failing comparisons). BS.lean has 566 (header 17, step/checker equation and inversion lemmas 83, step 45, use 209, inner spine 142, outer spine 56, final 14).
- **FS (+ quantification):** 835 lines (FS.lean), split as:

  | part | lines |
  |---|---|
  | header | 32 |
  | refutation witnesses | 21 |
  | definitions of r | 21 |
  | agreement and factoring (types 76, terms and step 194, checker 234, statements 24) | 528 |
  | b ⊆ ¬r | 169 |
  | footprint and miss witnesses | 64 |

  FS reuses about 25 lines of Leaf.lean and the inversion lemmas of BS.lean.
- **FC:** 64 lines (FC.lean).
- **Statements index:** 51 lines (Claims.lean).
- **Bridge:** 0 lines. Sf exports Impl, so `Sf.* = Impl.*` holds by `rfl`. No Sb ↔ Sf bridge either, since every helper calls `tshift` except `shift`, whose agreement takes 2 lines inside FS.lean.

BS/FS uses Lib?
- **BS:** no. It uses only the definitions of `Sb_tshift_tvar_no_incr` and Pred.lean.
- **FS:** yes, but only syntactic lemmas: `Lib.tcl`, `Lib.tcl_mono` and `Lib.tcl_tsubst` (Typ); the `Lib.tshift_*`/`Lib.tsubst_*` equation lemmas; and `Lib.getBound_*`/`Lib.getVar_*` (Env). It uses no typing relations, weakening, narrowing or preservation.
- **FC:** `Lib.pstep_preserves_mod_fuel`, `Lib.typeCheck_eq_typeCheckN`, and `Lib.FuelCounterexample.deepArr`.

axioms:
- 'SystemF.Claims.tshift_tvar_no_incr.BS' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'SystemF.Claims.tshift_tvar_no_incr.FC_refuted' depends on axioms: [propext]
- 'SystemF.Claims.tshift_tvar_no_incr.FC_mod_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'SystemF.Claims.tshift_tvar_no_incr.FC_fuel_saturated' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'SystemF.Claims.tshift_tvar_no_incr.fcWitnessN_998_prop_base' depends on axioms: [propext]
- 'SystemF.Claims.tshift_tvar_no_incr.FS_step_refuted' depends on axioms: [propext]
- 'SystemF.Claims.tshift_tvar_no_incr.FS_checker_refuted' depends on axioms: [propext]
- 'SystemF.Claims.tshift_tvar_no_incr.FS_refuted' depends on axioms: [propext]
- 'SystemF.Claims.tshift_tvar_no_incr.FS_restricted' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'SystemF.Claims.tshift_tvar_no_incr.member_sub_annotsBad' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'SystemF.Claims.tshift_tvar_no_incr.prop_eq_of_annotsGood' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'SystemF.Claims.tshift_tvar_no_incr.annotsClosed_not_enough' depends on axioms: [propext]
- 'SystemF.Claims.tshift_tvar_no_incr.agree_witness' depends on axioms: [propext]
- 'SystemF.Claims.tshift_tvar_no_incr.miss_witness' depends on axioms: [propext]
- 'SystemF.Claims.tshift_tvar_no_incr.reduct_side_witness' depends on axioms: [propext]
- 'SystemF.Claims.tshift_tvar_no_incr.collateral_witness' depends on axioms: [propext]

what was hard:
- **Finding the right abstraction for BS.** b has many cases: inner/outer leaf × polarity, four leaf sub-cases, `fromBound`, `sCannotBeUsed`, and `TApp` through an instantiated quantifier. What made it tractable is that, with `tshift = id`, the buggy `tsubst` is a leaf map. One lemma (`subCheck_lmap_false`) then propagates any failing leaf comparison through the shared skeleton, at any fuel, with the environment tracked only up to head constructors (`BndAgree`). The `TApp` cases reduce to leaf maps by composition (`lmap_comp`, `lmap_shift`), with `closedTyp S 0` making `S` invariant under the instantiation.
- **Before proving BS,** I searched for counterexamples: 4.2·10⁶ targeted random inputs of b's shape (567,949 valid, 73,715 members; a scratch `#eval`, not part of the proofs), with no unsound member.
- **Lean technicalities.**
  - `useFails`'s `let`/`match` body defeats `simp [useFails]` ("failed to generate equational theorem"); `delta useFails` works.
  - Case-splitting `ib[k]?` and the bound's head before simplifying keeps b's nested matches reducible.
  - The generated module's matchers differ from Impl's, so the agreement proofs case-split on the shared discriminant rather than using `rfl`.
- **FS.** Closed annotations are not enough: quantifier bounds that name outer quantifiers are read wrongly by the buggy `getBound` inside `subCheck`. That forced the `boundsClosed` part of r.
