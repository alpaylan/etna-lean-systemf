# SystemF/tsubst_tvar_no_shift claims
b: the closed term contains a redex (a β-redex `App (Abs _ _) _` or a type β-redex `TApp (TAbs _ _) _`, anywhere), and the type the type checker gives it (`getTyp 40 .Empty t`) mentions a dangling de Bruijn type variable (`typScoped T 0 = false`); uses checker: yes (buggy `getTyp 40` on the input, in the empty environment; the result is read only by b's own `typScoped`)
mutation touches: both. Only `tsubst`'s `TVar` branch changes (`y > x` stays `TVar y` instead of becoming `TVar (y-1)`). Through it, the step changes (`substTyp`, so `pstep` at type β-redexes) and so does the checker (`getTyp`'s `TApp` clause, so `typeCheck`). `tshift`, `shift`, `shiftTyp`, `subst`, `getBound`, `getVar`, `wfTyp`, `wfEnv`, `promoteTVar`, `subCheck` are unchanged (`Bridge.lean`).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `BS` (`bug_soundness`, BS.lean) | A member has a redex, so `Sb.pstep` returns `some` (`pstep_isSome_of_hasRedex`). P's reduct check ends in the unchanged `subCheck 1000 .Empty ty' T`, and a successful `subCheck` needs `T` closed (`Lib.sub_of_subCheck`, `Lib.Sub.wf`, `Lib.wfTyp_eq`). That contradicts the member's dangling variable in the same `T`. |
| FC as written | REFUTED | `FC_refuted` (`fix_correctness_refuted`, FC.lean) | Fuel witness: `fcWitness = ΛX<:Top. (ΛY<:Top. λx:X. λy:deepArr 997. y) [Top]`. It is a valid member (the buggy type is `∀X. TVar 1 → deepArr 997 → deepArr 997`), and `Spec.prop_SinglePreserve` gives `some false` on it: Sf's final `subCheck 1000` reaches `deepArr 997 <: deepArr 997` with fuel 997. With `deepArr 996` it gives `some true` (`fcWitnessN_996_prop_base`). Both checked by `decide`. |
| FC modulo fuel | RESTRICTED | `FC_mod_fuel` (`fix_correctness_mod_fuel`) | Follows directly from `Lib.pstep_preserves_mod_fuel 40` (Sf is Impl, no bridge needed). b plays no role: it holds for every input, and `Valid` and `member` are unused. |
| FC under a fuel hypothesis (optional) | not attempted | none | none |
| FS-step | REFUTED | `FS_step_refuted` (`fs_step_refuted`) | `ΛX<:Top. ΛY<:Top. (ΛZ<:Top. λx:Y. x) [Top]` (6 term nodes; an `#eval` enumeration found none with ≤ 5 nodes, using annotations from {Top, TVar 0..2, ∀Top.TVar 1, ∀Top.TVar 2}). Sb's reduct keeps the annotation `TVar 1` (= X); Sf's has `TVar 0` (= Y). Not trivial. |
| FS-checker | REFUTED | `FS_checker_refuted` (`fs_checker_refuted`) | `ΛX<:Top. λf:(∀Y<:Top. X). f [Top]` (4 term nodes, no redex, so not a member). Sb types `f [Top]` at `TVar 1` (dangling), Sf at `X`. Not trivial. |
| FS (conjunction) | REFUTED | `FS_refuted` (`fs_refuted`) | By the FS-checker witness. |
| FS quantified | RESTRICTED (clean sufficient condition plus factoring; not an exact footprint) | `FS_restricted`, `fs_of_annotsClosed`, `prop_eq_of_annotsClosed`, `P_iff_Pf_of_annotsClosed`, `member_sub_annotsOpen`, `tsubst_eq_iff`, `annotsOpen_agree`, `masked_witness`, `miss_witness`, `collateral_witness` | See below. |

FS quantified, in detail:
- **Mutated helper, exactly** (`tsubst_eq_iff`): `Sb.tsubst T x S = Sf.tsubst T x S ↔ Lib.tcl (x+1) T` (equivalently `typScoped T (x+1)`). The two differ exactly when `T` has a free variable above the substituted one.
- **r = `annotsClosed t`**: every type annotation in `t` (`Abs` and `TAbs` annotations, `TApp` arguments) is a closed type. This is a pure input condition, with no simulation.
  - `Valid x → r x → Sb x = Sf x` on the pair (`fs_of_annotsClosed`; Valid and ¬b are not even needed).
  - **Factoring lemma**: under r, `SpecSb.prop_SinglePreserve x.t = Spec.prop_SinglePreserve x.t`, so `P x ↔ Pf x` (`prop_eq_of_annotsClosed`, `P_iff_Pf_of_annotsClosed`). This covers the variant's own reduct checker: Sf's step keeps annotations closed (`annotsClosed_pstep`), and the two `getTyp`s agree on closed-annotation terms in closed environments at every fuel (`getTyp_agree`, via `getTyp_closed`: every computed type is closed, so each `tsubst B 0 S` has `B` closed under 1).
  - **b ⊆ ¬r** (`member_sub_annotsOpen`): under r the buggy type is Sf's closed type, so it is not dangling.
  - **r is not exact.** ¬r ∧ Sb x = Sf x, either with no `tsubst` call at all (`annotsOpen_agree`: `ΛX. λx:X. x`), or by **masking** (`masked_witness`: `ΛX.ΛY. λf:(∀Z.Y). (λg:Top. g) (f [Top])`, where the buggy `tsubst` fires but its result is compared only with `Top`). Masking also defeats any exact footprint phrased as "which `tsubst` calls fire": the composite agrees in places where the helper does not. The only exact footprint over the pair would be a **control-flow footprint** that replays both checkers and `pstep`, so none is claimed.
  - **¬r ∖ b** contains all three of the following.
    - Predicate incompleteness: `miss_witness`, the blind report's shortest miss `ΛX.ΛY. λx:Y. (ΛZ. x) [Top]`. It is valid, not a member, and `¬P`; the step agrees and the checker differs (`∀X.∀Y. Y→X`).
    - Collateral change: `collateral_witness = fsStepWitness`. It is valid, not a member, and P holds, yet both the step and the checker differ, consistently.
    - Agreement: `annotsOpen_agree` and `masked_witness`.
  - **Reduct-side checker difference** (`masked_witness`): the input pair agrees, but on the common reduct `ΛX.ΛY. λf:(∀Z.Y). f [Top]`, `Sb.getTyp 1000` and `Sf.getTyp 1000` give different types. Both verdicts are `some true` on this witness. Under r, there is no reduct-side difference (factoring lemma).

effort (non-blank lines):
- BS: 78 (BS.lean).
- FS (+ quantification): 403 (FS.lean, 440 incl. header). This splits into refutation witnesses 18, `tsubst_eq_iff` 19, `annotsClosed` agreement + factoring + b ⊆ ¬r 346, and footprint witnesses 37.
- FC: 42 (FC.lean).
- Statements index: 42 (Claims.lean).
- Bridge: 0 lines for Sf/Impl (Sf exports Impl, so it is `rfl`). The unchanged-helper bridge Sb ↔ Sf is 68 lines (Bridge.lean: `tshift_eq` … `subCheck_eq`), used by both BS and FS.

BS/FS uses Lib?
- BS: yes, light. It uses `Lib.sub_of_subCheck`, `Lib.Sub.wf`, `Lib.wfTyp_eq` and `Lib.tcl` (Rel/Env), and none of the metatheory.
- FS: yes, but only syntactic and basic lemmas: `Lib.tcl`, `Lib.tcl_mono`, `Lib.tcl_tsubst`, the `Lib.tshift_*`/`Lib.tsubst_*` equation lemmas, `Lib.getVar_ebound`, and `Lib.pstep_{abs,tabs,app,tapp}_some` (Preserve's equation lemmas). It uses no typing relations, weakening, narrowing or preservation.
- FC modulo fuel: `Lib.pstep_preserves_mod_fuel`.

axioms:
- 'BS' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'FC_refuted' depends on axioms: [propext]
- 'FC_mod_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'fcWitnessN_996_prop_base' depends on axioms: [propext]
- 'FS_step_refuted' depends on axioms: [propext]
- 'FS_checker_refuted' depends on axioms: [propext]
- 'FS_refuted' depends on axioms: [propext]
- 'FS_restricted' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'member_sub_annotsOpen' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'tsubst_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'prop_eq_of_annotsClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'annotsOpen_agree' depends on axioms: [propext]
- 'masked_witness' depends on axioms: [propext]
- 'miss_witness' depends on axioms: [propext]
- 'collateral_witness' depends on axioms: [propext]

what was hard:
- `pstep`'s overlapping match. I used its `eq_1`…`eq_6` equation lemmas with `t ≠ Abs`/`t ≠ TAbs` side conditions, as Lib does, because plain `simp [pstep]` unfolds too deep.
- Each generated module has its own matchers, so the Sb/Sf equalities need `split`/`cases` on the shared discriminant rather than `rfl`.
- An exact footprint is out of reach without replaying the code: masking (`masked_witness`) means a buggy `tsubst` call does not imply a pair difference. So the clean result is a sufficient condition with a full factoring lemma, not an exact characterization.
