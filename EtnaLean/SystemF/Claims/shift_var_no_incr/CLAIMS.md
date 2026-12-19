# SystemF/shift_var_no_incr claims

b: a β-redex `App (Abs A body) arg` substitutes `arg`, which has a free term variable, for a use of
the parameter sitting under at least one `Abs` of `body`. At that use site the variable's name
denotes a different term binder (capture), and that binder's annotation provably does not fit. There
are two classes. (A) `wrongTypeUse`: a binder chain around `App (Abs A body) (Var j)`, where `body`
is a chain with at least one `Abs` that returns the parameter, and the captured annotation clashes
in head with `A`. (B) `illTypedUse`: a single-redex term in which a captured free variable of `arg`
(or `arg = Var j` itself) heads an application to a term or to a type that its annotation's head
(`Top`/`∀`, resp. `Top`/`→`) cannot support. uses checker: no (it only matches on shapes and
annotation heads).

mutation touches: step only. `shift`'s `Var` case returns `Var y` without incrementing, so `shift`
is the identity (`shift_id`), and it reaches the code only through `subst`'s `Abs` case, hence
`pstep`. The checker (`getVar`, `getBound`, `wf*`, `promoteTVar`, `subCheck`, `getTyp`,
`typeCheck`) never calls `shift`, so it equals the base checker as a function (`Bridge.lean`:
`getTyp_eq`, `subCheck_eq`, `typeCheck_eq`, `mtypeCheck_eq`).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `claim_BS` (= `bug_soundness`, BS.lean) | Stronger: for a valid member, Sb's checker rejects Sb's reduct at the input's type at **every** fuel (`member_reduct_rejected`). Class A: the input's and the reduct's types are the same `Arr`/`All` wrapper around types whose heads clash (`Clash`, `useChain_clash`, `wrongTypeUse_reduct_clash`), so `subCheck` is false at any fuel (`Clash.subCheck_false`). Class B: the reduct is untypable at any fuel (`argHeadBad_getTyp_none`, `bodyUseBad_getTyp_none`, `illTypedUse_reduct_untypable`). |
| FC as written | REFUTED (fuel) | `claim_FC_as_written_refuted` (`fcWitness`, FC.lean) | Fuel witness: `λx:deepArr 999. (λp:Top→Top. λq:Top. p) x`, a class-A member and valid. Sf's reduct `λx:deepArr 999. λq:Top. x` fails `typeCheck` at fuel 1000 only because comparing `deepArr 999` with itself needs fuel 1000. Checked by `decide`, `maxRecDepth 200000`. |
| FC modulo fuel | RESTRICTED | `claim_FC_mod_fuel` (= `fc_mod_fuel`) | One line, from `Lib.pstep_preserves_mod_fuel 40`. It holds for every input, so b plays no role. |
| FC under a fuel hypothesis (optional) | RESTRICTED | `claim_FC_fuel_hyp` (= `fc_of_fuel_1000_suffices`) | Hypothesis: for the reduct t' of Sf and the input's type ty, if `typeCheckN n t' ty` holds for all large n then it holds at n = 1000 ("fuel 1000 suffices"). Under it, `Pf x` holds. Again b plays no role. Without the hypothesis it is REFUTED (row above). |
| FS-step | REFUTED | `claim_FS_step_refuted` (`fsWitness`, FS.lean) | `λy:Top. (λp:Top. λq:Top. p) y` (6 nodes, minimal: the argument needs a free variable and the parameter needs one `Abs` above it). It is valid and not in b. Sb steps to `λy. λq. q`, Sf to `λy. λq. y`. Its P holds (both types are `Top→Top→Top`), so this is a collateral change. |
| FS-checker | PROVED, **trivial** | `claim_FS_checker` (= `fs_checker`) | Holds for every input (`getTyp_eq`): the checker does not call `shift`. Not evidence about b. |
| FS (conjunction) | REFUTED | `claim_FS_refuted` | Same witness (FS-step). |
| FS quantified | see below | `claim_P_factoring`, `claim_S_eq_of_redexArgsClosed`, `claim_member_S_ne`, `member_not_redexArgsClosed`, `notClosed_but_equal`, `incompleteWitness_facts`, `collateral_change` | Factoring lemma, a one-sided clean footprint, b ⊆ diff, and witnesses for both kinds of diff ∖ b. |

FS quantified, in detail:
- **Factoring / no reduct-side checker differences** (`claim_P_factoring` = `P_iff`): `P x ↔ Holds
  (match Sf.getTyp 40 .Empty x.t with none => none | some ty => some (SpecLib.mtypeCheck
  (Sb.pstep x.t) ty))`. So P reads the buggy code only through `Sb.pstep`. The input's type and the
  reduct's check use a checker equal to the base one, so Sb's and Sf's `typeCheck` never disagree
  on a reduct. Corollary `P_iff_Pf_of_pstep_eq`: if the steps agree, then `P x ↔ Pf x`. So the
  projection α = `pstep` is exact for P.
- **Clean sufficient condition r = `redexArgsClosed`** (pure input condition, no simulation): every
  β-redex `App (Abs _ _) u` in `x.t` has an argument `u` with no free term variable. Then
  `Sb x = Sf x` on the pair (`claim_S_eq_of_redexArgsClosed`, by `pstep_eq_of_redexArgsClosed`,
  `subst_eq_of_closed`, `impl_pstep_closed`). It is **one-sided, not exact**:
  `notClosed_but_equal` (`λy:Top. (λp:Top. p) y`) has a non-closed argument and the same step. An
  exact footprint would have to follow `pstep`'s parallel reduction: whether the parameter occurs
  under an `Abs`, and whether an outer redex discards or duplicates an inner difference. That is a
  control-flow footprint, and I did not state one.
- **b vs footprint**: `claim_member_S_ne`: for every valid member, `Sb.pstep x.t ≠ Sf.pstep x.t`.
  Proof: BS's all-fuel rejection, together with `Lib.pstep_preserves_mod_fuel` (Sf's reduct is
  accepted at all large fuels) and the checker bridge. Hence, on valid inputs,
  **b ⊆ {Sb ≠ Sf} ⊆ ¬r** (`member_not_redexArgsClosed`).
- **{Sb ≠ Sf} ∖ b** has both kinds:
  - predicate incompleteness: `incompleteWitness` = `ΛX<:Top. λf:Top→X. (λg:X→X. λy:X. g) f`
    (the blind report's first gap example) is valid, not in b, steps differently, and fails P
    (`incompleteWitness_facts`, `incompleteWitness_not_P`);
  - collateral change: `fsWitness` is valid, not in b, steps differently, and satisfies P
    (`collateral_change`).
- Outside the difference set, P(Sb) = P(Sf) (factoring), and that is false only by fuel
  (`Lib.prop_SinglePreserve_false_fuel`).

effort: BS 641 lines (BS.lean minus the header comment; no `Lib`, only the buggy definitions). FS
68 lines (FS.lean up to the quantification, header included: FS-checker, FS-step / FS witnesses) plus quantification 289 lines (factoring 17,
sufficient condition 218, b ⊆ diff 27, diff ∖ b witnesses 27). Bridge 93 lines (Bridge.lean:
`tshift`, `tsubst`, `shiftTyp`, `substTyp`, `fromMaybe`, `getVar`, `getBound`, `wfTyp`, `wfEnv`,
`promoteTVar`, `subCheck`, `getTyp`, `typeCheck`, `mtypeCheck`). FC 66 lines. Claims.lean 64
lines (restatements). BS/FS uses Lib? BS: no. FS-step / FS-checker: no (`decide` and the bridge).
Quantification: yes. `member_pstep_ne` uses `Lib.pstep_preserves_mod_fuel` and `Lib.typeCheckN`,
and `impl_pstep_closed` uses the basic equation lemmas `Lib.pstep_abs_some`, `pstep_tabs_some`,
`pstep_app_some`, `pstep_tapp_some`. FC: `Lib.pstep_preserves_mod_fuel`,
`Lib.typeCheck_eq_typeCheckN`, `Lib.FuelCounterexample.deepArr`.

axioms:
```
'SystemF.Claims.shift_var_no_incr.claim_BS' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.shift_var_no_incr.claim_FC_as_written_refuted' depends on axioms: [propext]
'SystemF.Claims.shift_var_no_incr.claim_FC_mod_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.shift_var_no_incr.claim_FC_fuel_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.shift_var_no_incr.claim_FS_step_refuted' depends on axioms: [propext]
'SystemF.Claims.shift_var_no_incr.claim_FS_checker' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.shift_var_no_incr.claim_FS_refuted' depends on axioms: [propext]
'SystemF.Claims.shift_var_no_incr.claim_P_factoring' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.shift_var_no_incr.claim_S_eq_of_redexArgsClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.shift_var_no_incr.claim_member_S_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.shift_var_no_incr.P_iff_Pf_of_pstep_eq' depends on axioms: [propext, Quot.sound]
'SystemF.Claims.shift_var_no_incr.notClosed_but_equal' depends on axioms: [propext]
'SystemF.Claims.shift_var_no_incr.member_not_redexArgsClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
'SystemF.Claims.shift_var_no_incr.incompleteWitness_not_P' depends on axioms: [propext]
'SystemF.Claims.shift_var_no_incr.incompleteWitness_facts' depends on axioms: [propext]
'SystemF.Claims.shift_var_no_incr.collateral_change' depends on axioms: [propext]
```

what was hard: BS was the bulk of the work, though the argument itself is direct. Fuel helps BS: a
fuel failure only makes the reduct's check more `false`, so no `Lib` metatheory was needed. The
proof shows the reduct is rejected at every fuel, by two invariants. First, the predicate's binder
lists are the environments' term-variable annotations (`termAnns`). Second, `getVar` returns a
`tshift` iterate of the entry, so it keeps the head (`getVar_headOf`). The B-class walk over
`bodyUseBad` must carry the argument up to `shiftTyp` (under `TAbs` the substituted argument is
`shiftTyp 0 arg`). `argHeadBad` and variables cannot see that change (`argHeadBad_shiftTyp`). The
technical friction came from the blind predicate's overlapping match clauses (`App (Var i) u`
before `App t u`, `App (Abs ..) ..` before `App t u`). These needed catch-all equation lemmas
(`argHeadBad_app`, `bodyUseBad_app`, `illTypedUse_app`, …), because `simp` unfolds nested
constructors too eagerly. The bridge equalities over `match` needed `rfl` after `simp`, since
Sb's and Impl's auxiliary matchers are different constants.
