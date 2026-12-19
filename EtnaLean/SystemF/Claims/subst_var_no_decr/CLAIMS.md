# SystemF/subst_var_no_decr claims
b: call a λ "plain" when it is not the function of a β-redex `App (Abs _ _) _`. `member x = escapesScope 0 x.t` holds when `x.t` has a term-variable occurrence `Var y` with y ≥ the number of plain λ's above it. So its index counts a β-redex λ as a binder, and the plain λ's alone cannot keep it in scope. The occurrence is reached without entering a β-redex argument, except the argument of `App (Abs _ b) a` when `b` uses its bound variable on a β-redex-free path (`usesBoundVar 0 b`). Entering a redex body with no plain λ above it raises the bound to 1 (`max k 1`). uses checker: no (none of getTyp / typeCheck / subCheck / promoteTVar / getVar / getBound / wf*)
mutation touches: step only. It changes `subst` (the `Var y`, `y > x` case returns `Var y`, not `Var (y - 1)`). Only `pstep` calls `subst`. The checker (`getVar`, `getBound`, `wfTyp`, `wfEnv`, `promoteTVar`, `subCheck`, `getTyp`, `typeCheck`) is the base checker: `Bridge.lean`, `getTyp_eq`, `typeCheck_eq`.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` | `escapesScope_sbRed`: `escapesScope k t` ⇒ the buggy reduct `fromMaybe t (pstep t)` has a var past k binders (`hasFree k`). `getTyp_closed`: a typed term has none. So `pstep x.t ≠ none`, `getTyp 1000 .Empty t' = none` and `typeCheck` is false, at any fuel: the failure is a scope failure, not a fuel failure. |
| FC as written | REFUTED | `fc_refuted` | Fuel witness `λx:deepArr 999. (λy:Top. x) x` (`fcWitness`): Valid, member, and `SpecSf.prop_SinglePreserve = some false` (`decide`, maxRecDepth 200000). The base reduct `λx:deepArr 999. x` needs fuel 1001. 999 is the least n for this shape (`deepArr n → deepArr n` needs n + 2). |
| FC modulo fuel | RESTRICTED | `fc_mod_fuel` | Follows directly from `Lib.pstep_preserves_mod_fuel 40`. It holds for every typed input, so b plays no role. |
| FC under a fuel hypothesis (optional) | RESTRICTED | `fc_of_fuel_saturated` | Hypothesis: fuel 1000 is saturated for the base reduct's check (`∀ n ≥ 1000, typeCheckN n .Empty t' ty = typeCheckN 1000 .Empty t' ty`). Justification: by `Lib` the check is eventually true, so with this hypothesis it is already true at 1000. Without the hypothesis it is REFUTED (`fc_refuted`). |
| FS-step | REFUTED | `fs_step_refuted` | `fsWitness = λa:Top. λb:Top. (λc:Top. b) b` (6 nodes): Valid, non-member. The buggy step gives `λa.λb. a` (the undecremented `Var 1`) and the base step `λa.λb. b`. It is the smallest: an `#eval` enumeration (types in {Top, TVar 0, Top→Top}) found no valid non-member with ≤ 5 nodes whose step changes. `P` still holds on it (`fsWitness_P`). Not trivial. |
| FS-checker | PROVED | `fs_checker` (via `getTyp_agree`) | **Trivial component**: it holds for every input (`Sb.getTyp = Sf.getTyp`, `getTyp_eq`), because the mutation does not reach the checker. It is not evidence about b. |
| FS (conjunction) | REFUTED | `fs_refuted` | Same witness, through the step conjunct. |
| FS quantified | RESTRICTED (sufficient condition, not exact) | `fs_of_redexBodiesClosed`, `member_not_redexBodiesClosed`, `prop_eq_of_pstep_eq`, `P_iff_Pf_of_redexBodiesClosed`, `redexBodiesClosed_not_exact`, `wrongBinderWitness_not_P` | See "FS quantified" below. |

**FS quantified.**
- **The condition r.** r = `redexBodiesClosed`, a pure input condition (no replay of the reduction): the body `b` of every β-redex `App (Abs _ b) a` of `x.t` has `hasFree 1 b = false`, i.e. no variable in it points past the redex's own λ.
- **Sufficiency.** r ⇒ (Sb.pstep, Sb.getTyp 40) = (Sf.pstep, Sf.getTyp 40). This holds for every input, valid or not: `fs_of_redexBodiesClosed`, via `pstep_eq_of_redexBodiesClosed`.
- **Factoring.** `prop_eq_of_pstep_eq`: P reads the pair only. Its reduct-side `typeCheck` is the same function for Sb and Sf (`typeCheck_eq`), so there are **no reduct-side checker differences**. Hence r ⇒ (P x ↔ Pf x).
- **r vs b.** b ⊆ ¬r on valid inputs (`member_not_redexBodiesClosed`). ¬r ∖ b contains both kinds of input:
  - **predicate incompleteness**: `λa:Top. λb:∀Top.Top. (λc:Top. b) b`, with ¬P (`wrongBinderWitness_not_P`; the blind report's "wrong binder" class);
  - **collateral change**: `fsWitness`, where the step changed but P holds (`fsWitness_P`).
- **Not exact.** `footprintGapWitness = λa:Top. (λc:Top. λd:Top. d) ((λe:Top. a) a)` (9 nodes) is in ¬r ∖ b, but the two steps agree: the inner bad body sits in an argument that the outer redex discards. The buggy and base `subst` can also cancel on differing bodies.
- **Exact footprint.** I found no pure input condition that is exact. An exact footprint would have to replay `pstep`'s nested substitutions (a **control-flow footprint**), and I do not give one.
- **Empirical check (not a proof).** r was exact (¬r ⇔ the steps differ) on all valid terms with ≤ 6 nodes (types in {Top, TVar 0, Top→Top}) and with ≤ 8 nodes (Top only).

effort: BS 279 lines (`Scope.lean` 250 + 29 in `Claims.lean`). FS + quantification 232 lines (`Footprint.lean` 138 + 94 in `Claims.lean`; this reuses `Scope.lean`'s `hasFree`/`sbRed` lemmas). FC 45 lines. Bridge 106 lines (`Bridge.lean`: Sb's `tshift`, `tsubst`, `shift`, `shiftTyp`, `substTyp`, `fromMaybe`, `getVar`, `getBound`, `wfTyp`, `wfEnv`, `promoteTVar`, `subCheck`, `getTyp`, `typeCheck` equal Impl's; `rfl` fails at the top, so each is by induction). BS/FS uses Lib? **no**: both use only the definitions plus their own lemmas. FC modulo fuel and FC under a fuel hypothesis use `Lib.pstep_preserves_mod_fuel` and `Lib.typeCheck_eq_typeCheckN`. FC as written uses only the definition `Lib.FuelCounterexample.deepArr`.
axioms (`lake lean EtnaLean/SystemF/Claims/subst_var_no_decr/Axioms.lean`):
```
bug_soundness: [propext, Classical.choice, Quot.sound]
fc_refuted: [propext]
fc_mod_fuel: [propext, Classical.choice, Quot.sound]
fc_of_fuel_saturated: [propext, Classical.choice, Quot.sound]
fs_step_refuted: [propext]
fs_checker: [propext, Quot.sound]
fs_refuted: [propext]
fsWitness_P: [propext]
fs_of_redexBodiesClosed: [propext, Classical.choice, Quot.sound]
member_not_redexBodiesClosed: [propext, Classical.choice, Quot.sound]
prop_eq_of_pstep_eq: [propext, Quot.sound]
P_iff_Pf_of_redexBodiesClosed: [propext, Classical.choice, Quot.sound]
redexBodiesClosed_not_exact: [propext]
wrongBinderWitness_not_P: [propext]
getTyp_eq: [propext, Quot.sound]
typeCheck_eq: [propext, Quot.sound]
```
what was hard:
- **BS.** It went as the blind report predicted, and was easier than feared. The functional induction principles `escapesScope.induct` / `usesBoundVar.induct` (with their non-overlap hypotheses for `App`) take care of the overlapping `App (Abs ..)` / `App` patterns. The `max k 1` step is one `hasFree_mono` plus `hasFree_subst_above` (substituted index 0 < max k 1). The `TApp (TAbs ..)` redex goes through the `TApp` IH, since `hasFree` and `usesVar` are invariant under `substTyp`.
- **Bridge.** The generated copies are textually the base code but not definitionally equal at the top (structural recursion on a variable). `simp` does not rewrite the copy's `Decidable` instances inside `if`, so those cases need a `split`.
- **Exact footprint.** This was the real difficulty. Discarded arguments and index cancellation make every exact characterisation a replay of `pstep`.
