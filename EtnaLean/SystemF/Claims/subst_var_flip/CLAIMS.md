# SystemF/subst_var_flip claims

b: some term-variable occurrence in the input names a binder that lies beyond every λ that survives the step. Take the path to an occurrence `Var y` through λ/Λ bodies, either side of a non-redex application, the function of a type application, β-redex bodies, and a redex argument only when that redex's body uses its parameter directly (`usesParam 0 body`). If the path has `m` λs and `p` of them are plain (not redex λs), b asks for `p ≤ y < m`, with strict `p < y` when the outermost λ on the path is a redex λ. uses checker: no.

mutation touches: **step only**. Only `subst` changes (the `Var` case is flipped: `y < x ↦ Var (y-1)`, `y > x ↦ Var y`), and only `pstep` calls it. The checker (`tshift`, `tsubst`, `getVar`, `getBound`, `wf*`, `promoteTVar`, `subCheck`, `getTyp`, `typeCheck`) never calls `subst`, so it is the base checker (`Bridge.lean`, e.g. `Bridge.getTyp_eq : Sb.getTyp = Sf.getTyp`, `Bridge.typeCheck_eq`).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `claim_BS` (= `bug_soundness`, `BugSoundness.lean`) | Invariant `outruns_hasFree`: `outruns m p r t` ⇒ the parallel reduct `fromMaybe t (pstep t)` has a free term variable of index `≥ p` (`≥ p+1` when `r`), under the side condition `m = 0 ∨ 0 < p ∨ r`, which every recursive call of `outruns` keeps. Buggy `subst u x s` keeps every `Var y` with `y > x` (`hasFree_subst_low`). `shift` only raises indices, so substituting at a direct parameter occurrence keeps the argument's free variables (`hasFree_subst_occ`, `usesParam_occ`). A free variable makes `getTyp` (at any fuel) `none` (`getTyp_none_of_hasFree`). If `pstep` did not fire, the input itself would be untypeable, which contradicts `Valid`. So `pstep` fires, `typeCheck` rejects the reduct, and `prop = some false`. |
| FC as written | REFUTED (by fuel) | `claim_FC_as_written_refuted` (`FC.fcFuelWitness*`) | Fuel witness `λx:deepArr 999. (λy:Top. x) x`, i.e. `Abs (deepArr 999) (App (Abs Top (Var 1)) (Var 0))`. This is the smallest member `λx:Top.(λy:Top.x) x` with the annotation of `Lib.fuelWitness 999` put on its outer λ. It is valid and a member, and `SpecSf.prop_SinglePreserve = some false`: the base reduct `λx:deepArr 999. x` needs fuel 1001. Checked by `decide` (`maxRecDepth 200000`). No defect other than fuel. |
| FC modulo fuel | RESTRICTED | `claim_FC_mod_fuel` (= `fix_correctness_mod_fuel`) | Direct from `Lib.pstep_preserves_mod_fuel 40`. It holds for **every** input. `Valid` and `member` are unused, so b plays no role. |
| FC under a fuel hypothesis (optional) | RESTRICTED | `fix_correctness_of_fuel_stable` | Hypothesis: for the base reduct `t'` and the input type `ty`, `∀ n ≥ 1000, typeCheckN n .Empty t' ty = typeCheckN 1000 .Empty t' ty`, i.e. fuel 1000 already gives the final verdict. Then `Pf x` holds, for every input (b plays no role). Without the hypothesis it is REFUTED by the fuel witness above. |
| FS-step | REFUTED | `claim_FS_step_refuted` (`FS.fsStepWitness*`) | Witness `λx:Top. λy:Top. (λz:Top. y) y` = `Abs Top (Abs Top (App (Abs Top (Var 1)) (Var 0)))` (6 term nodes). It is valid and `member = false`. Sb steps to `λx.λy. x` (`Var 1`), Sf to `λx.λy. y` (`Var 0`). An exhaustive `#eval` scratch search over types {Top, Top→Top, ∀X<:Top.X, TVar 0} found no witness with ≤ 5 nodes and 30 with 6; this one comes first. Not trivial. |
| FS-checker | PROVED (**trivial**) | `claim_FS_checker` (= `FS.fs_checker`, from `Bridge.getTyp_eq`) | Holds for **every** input, because the checker does not call `subst`. It says nothing about b. |
| FS (conjunction) | REFUTED | `claim_FS_refuted` | By the FS-step witness. Since the checkers are equal, `Sb x = Sf x ⟺ Sb.pstep x.t = Sf.pstep x.t`. |
| FS quantified | see note | `FS.P_iff_verdict`, `FS.Pf_iff_verdict`, `claim_member_step_differs`, `FS.fsStepWitness_P`, `FS.gapWitness_*`, `FS.pstep_eq_of_agree`, `FS.compensationWitness_*` | See "FS quantification" below. |

## FS quantification

**Factoring lemma.** `P x ↔ Holds ((Sf.getTyp 40 .Empty x.t).map (SpecLib.mtypeCheck (Sb.pstep x.t)))` and `Pf x ↔` the same with `Sf.pstep`. P and Pf apply the same (base) checker to the same input type and differ only in the step. So there are **no reduct-side checker differences**.

**Step footprint.** r x := `Sb.pstep x.t = Sf.pstep x.t`. This is exact by definition, but it is not a pure input condition.
- **b ⊆ ¬r on valid inputs** (`claim_member_step_differs`): on a valid member, the buggy reduct has a free variable, while the base reduct is typed at some fuel (`Lib.pstep_preserves_mod_fuel`). So the two reducts differ.
- **¬r ∖ b is non-empty and contains both kinds of input:**
  - *collateral change*: `fsStepWitness` (step differs, `P` holds: `prop = some true`). Both binders are `Top`, so the rebinding is harmless.
  - *predicate incompleteness*: `gapWitness` = `λx:Top. λy:(∀X<:Top.X). (λz:Top. y) y` (the blind author's gap (1)). It is valid and `member = false`. Sb's `prop = some false` (the reduct `λx.λy. x` is closed but has a non-subtype type), while Sf's `prop = some true`.
- Clean vs control-flow: **no exact pure-input footprint is claimed.** Exactness fails for structural reasons. Arguments the body discards erase differences in them. Two wrong renumberings can also cancel: `compensationWitness` = `λx:Top.λy:Top.(λa:Top.(λb:Top. a) y) x` is valid and not a member, and its steps are equal (`compensationWitness_steps_equal`).
- **Sufficient control-flow footprint** `FS.Agree` (it replays Sf's step on redex bodies): `Agree t → Sb.pstep t = Sf.pstep t` (`pstep_eq_of_agree`). Here `Agree` asks that every contracted β-redex's base-stepped body satisfies `substSame 0`: every `Var y` at cutoff `c` has `y = c ∨ y = 0`, the exact pointwise condition for the buggy and base `subst` to agree on the same body (`subst_eq_of_substSame`). It is one-sided: `compensationWitness` has `Agree = false` but equal steps.

effort (lines incl. docs/blank, by file): BS **322** (`BugSoundness.lean`; also provides `member_reduct`, reused by FS). FS + quantification **228** (`FixSoundness.lean`): FS-step witness ~20, factoring ~20, b ⊆ ¬r ~15, incompleteness witness ~15, `Agree` sufficient footprint + compensation ~110. The Sb-checker = Sf-checker bridge is **102** (`Bridge.lean`). It *is* the FS-checker proof, and the `shift`/`shiftTyp`/`substTyp` parts are used by `Agree`. The Sf/Impl bridge is 0 lines (`Sf` exports `Impl`, `rfl`). FC is 66 lines (`FixCorrectness.lean`) and `Claims.lean` 50. BS uses Lib? **no** (only the buggy definitions). FS-step / FS-checker use Lib? **no**. Quantification uses Lib? Only `claim_member_step_differs` (`Lib.pstep_preserves_mod_fuel`, for b ⊆ ¬r). FC uses `Lib.pstep_preserves_mod_fuel`, `Lib.typeCheckN`, `Lib.typeCheck_eq_typeCheckN`, `Lib.FuelCounterexample.deepArr`.

axioms (`lake lean EtnaLean/SystemF/Claims/subst_var_flip/Axioms.lean`):
```
claim_BS: [propext, Classical.choice, Quot.sound]
claim_FC_as_written_refuted: [propext]
claim_FC_mod_fuel: [propext, Classical.choice, Quot.sound]
fix_correctness_of_fuel_stable: [propext, Classical.choice, Quot.sound]
claim_FS_step_refuted: [propext]
claim_FS_checker: [propext, Quot.sound]
claim_FS_refuted: [propext]
claim_member_step_differs: [propext, Classical.choice, Quot.sound]
FS.fsStepWitness_P, FS.Pf_iff_verdict, FS.gapWitness_{P,Pf,not_member,valid}, FS.compensationWitness_{not_agree,steps_equal,not_member,valid}: [propext]
FS.P_iff_verdict: [propext, Quot.sound]
FS.pstep_eq_of_agree: [propext, Classical.choice, Quot.sound]
```

what was hard:
- **Finding the BS invariant.** The goal is to state "the reduct has an unbound variable" compositionally. `hasFree k` (a free variable of index `≥ k` relative to the subterm) is enough, with the bound `p` (`p+1` when `outerRedex`). The edge case `y = x` at the outermost redex λ needed a side condition, `m = 0 ∨ 0 < p ∨ r`, kept by `outruns`'s recursion. This is what makes `hasFree_subst_low` applicable when `p = 0`.
- **Overlapping patterns in `pstep` / `outruns` / `usesParam`** (`App (Abs _ _) _` before `App f a`; `TApp (TAbs _ _) _` before `TApp t _`). The proofs enumerate head constructors and use the generated `pstep.eq_3` / `pstep.eq_6` with their non-overlap hypotheses.
- **The bridge.** Different matcher constants made the `match` terms syntactically unequal, so each one is closed by splitting both matches.
- **No clean exact FS footprint** (erasure and compensation); only a one-sided control-flow footprint is given.
