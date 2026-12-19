# SystemF/get_bound_no_shift claims
b: the input, under any number of term/type abstractions, is a type-application redex `(ΛX<:B0. b) [A]`. Its body `b`, under further abstractions (`j` of them type abstractions), contains a bounded use `ΛY<:bnd. λy:Y. u`, where `y` is applied through its bound: `bnd = D → E` with `u = y v`, or `bnd = ∀Z<:D. E` with `u = y [C]`. In addition, one of the following holds:
- the result part `E` mentions `X`, or the variable `W` just outside `X`, at a polarity where the missing shift makes the input's type and the reduct's type disagree (four cases, which depend on `A` being a type variable or of the other kind than `bnd`, and on `j = 0`);
- the argument slot `D` is exactly `X` and the argument is `y` / `Y` itself, with `A = TVar k`, `k + j ≥ 1`, or `A` of the other kind.

uses checker: no (`member` is purely syntactic).

mutation touches: the checker only. `getBound` returns the stored bound unshifted. Through it, `promoteTVar`, `subCheck`, `getTyp` and `typeCheck` change. `wfTyp` and `wfEnv` read only `isSome`, which is unchanged. `tshift`, `shift`, `shiftTyp`, `tsubst`, `subst`, `substTyp`, `fromMaybe`, `pstep` and `getVar` are unchanged (Bridge.lean: `tshift_eq` … `pstep_eq`, `getVar_eq`, `wfTyp_eq`, `wfEnv_eq`).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `BS` (`bug_soundness`, BS.lean) | General proof over all members, using only Sb's definitions. A member steps. The reduct's type, if `getTyp 1000` gives one, has the same constructors as the input's type along the wrappers, the `∀Y<:bnd'. Y → _` of the bounded use, and the path through `E` to the leaf that `resultMentions` picks. `subCheck` is an `&&` at each of these constructors, so a failing leaf makes it false at any fuel and in any environment (`tmap_leaf`, `resultMentions_bad`). The leaves are a non-variable `<:` a variable (cases 1 and 4), or `TVar d <:` something that clashes with `Y`'s unshifted bound, found at index `d` (cases 2 and 3). In the argument-slot case, the reduct's own check `Y <: A'` fails, so `getTyp` gives `none` (`argSlot_bad`). Running out of fuel only makes the reduct check false, so fuel never helps it. |
| FC as written | REFUTED | `FC_refuted` (`fix_correctness_refuted`, FC.lean) | Fuel witness: `fcWitness = λz:deepArr 999. (ΛX<:Top. ΛY<:(Top→X). λy:Y. y y) [Top]`, a valid member (case 1). On it `Spec.prop_SinglePreserve` is `some false`: Sf's final `subCheck 1000` compares `deepArr 999` with itself at fuel 999. With `deepArr 998` the result is `some true` (`fcWitnessN_998_prop_base`). All checked by `decide`. |
| FC modulo fuel | RESTRICTED | `FC_mod_fuel` (`fix_correctness_mod_fuel`) | Direct from `Lib.pstep_preserves_mod_fuel 40` (Sf is Impl, so no bridge is needed). b plays no role: the statement holds for every input, and `Valid` and `member` are unused. |
| FC under a fuel hypothesis (optional) | not attempted | none | none |
| FS-step | PROVED (trivial) | `FS_step` (`fs_step`, from `pstep_eq`) | `pstep` does not call `getBound`, so `Sb.pstep = Sf.pstep` on every term. Not evidence about b. |
| FS-checker | REFUTED | `FS_checker_refuted` (`fs_checker_refuted`) | `ΛA<:Top. ΛB<:(∀Z<:Top. A). λb:B. b [Top]`: 5 term nodes, no redex, not a member. An `#eval` enumeration found no witness with ≤ 4 nodes (annotations from {Top, TVar 0, TVar 1, Top→TVar 0, Top→TVar 1, ∀Top.TVar 1, ∀Top.TVar 2}). Sb reads `B`'s bound as `∀Z. B` and types `b [Top]` at `B`; Sf types it at `A`. Not trivial. |
| FS (conjunction) | REFUTED | `FS_refuted` (`fs_refuted`) | By the FS-checker witness. |
| FS quantified | RESTRICTED (clean sufficient condition plus factoring; not an exact footprint) | `FS_restricted`, `fs_of_boundsClosed`, `prop_eq_of_boundsClosed`, `P_iff_Pf_of_boundsClosed`, `member_sub_boundsOpen`, `boundsOpen_agree`, `masked_witness`, `miss_witness`, `reduct_side_witness`, `collateral_witness` | See below. |

FS quantified, in detail:
- **r = `boundsClosed t`**: every type-variable bound in the input is a closed type. That covers every `TAbs` annotation and every `∀` bound inside any annotation (`Abs`/`TAbs` annotations, `TApp` arguments). It is a pure input condition, with no simulation.
  - `r x → Sb x = Sf x` on the pair (`fs_of_boundsClosed`; Valid and ¬b are not needed). The proof keeps the environment's bounds closed and shows that `Sb.getBound = Sf.getBound` there (`getBound_agree`: shifting a closed type does nothing). Every type the checker builds keeps its `∀` bounds closed (`getTyp_bc`), so `promoteTVar`, `subCheck` and `getTyp` agree (`promoteTVar_agree`, `subCheck_agree`, `getTyp_agree`) at every fuel.
  - **Factoring lemma**: under r, `SpecSb.prop_SinglePreserve x.t = Spec.prop_SinglePreserve x.t`, so `P x ↔ Pf x` (`prop_eq_of_boundsClosed`, `P_iff_Pf_of_boundsClosed`). This covers the variant's own reduct checker: the base step keeps r (`boundsClosed_pstep`), so the two `typeCheck`s agree on the reduct.
  - **b ⊆ ¬r** (`member_sub_boundsOpen`): a member's bound `bnd` mentions `X` or `W`, or has `D = TVar j`, so it is not closed.
  - **r is not exact.** In some ¬r inputs the pair is equal:
    - an open bound that is never looked up (`boundsOpen_agree`: `ΛA. ΛB<:A. λx:B. x`);
    - **masking** (`masked_witness`: `ΛA. ΛB<:(∀Z.A). λb:B. (λg:Top. g) (b [Top])`). The buggy lookup fires, but its result is compared only with `Top`.

    Since FS-step is trivial, the pair differs exactly when the input's `getTyp 40` differs. The only exact footprint would therefore be a **control-flow footprint** that replays `getTyp`'s bound lookups, so none is claimed.
  - **¬r ∖ b** contains:
    - predicate incompleteness: `miss_witness`, the blind report's gap (b), `(ΛX. ΛY<:(X→Top). λy:Y. y y) [Top→Top]`. It is valid, not a member, and ¬P. Sb accepts it and Sf rejects it.
    - collateral change: `collateral_witness = fsCheckerWitness`. It is valid, not a member, and P holds (no redex), yet the checker differs.
    - agreement: `boundsOpen_agree` and `masked_witness`.
  - **Reduct-side checker differences.**
    - `masked_witness`: the input pair agrees, but on the common reduct (the term of `fsCheckerWitness`) `Sb.getTyp 1000` and `Sf.getTyp 1000` give different types. Both verdicts are `some true`.
    - `reduct_side_witness`: the blind report's gap (a), a bound chain `(ΛX. ΛV<:X. ΛY<:(∀Z<:V. Z). λy:Y. y [V]) [Top]`. It is valid and not a member, and the pair agrees: same step and the same input type on both checkers. Yet `¬P` and `Pf` both hold, because the two checkers disagree on the reduct. So equality of the pair does not imply `P ↔ Pf`. Under r it does (factoring lemma).

effort (non-blank lines):
- BS: 595 (BS.lean). This splits into:
  - header: 19
  - `shiftN`/`tmap`/`substF`/`hd`/`clash` and their lemmas: 70
  - `subCheck` leaf lemmas: 35
  - the polarity walk `tmap_leaf` and the four-case `resultMentions_bad`, plus `argSlot_bad`: 136
  - checker inversion lemmas: 100
  - step lemmas: 20
  - the bounded use, the redex body, the wrappers, and the final theorem: 215
- FS (+ quantification): 598 (FS.lean). This splits into:
  - header and refutation witnesses: 39
  - condition definitions and closedness lemmas: 75
  - checker agreement under r: 195
  - step preserves r: 105
  - pair equality and factoring: 29
  - b ⊆ ¬r: 106
  - footprint witnesses: 49
- FC: 42 (FC.lean).
- Statements index: 42 (Claims.lean).
- Bridge: 0 lines for Sf/Impl (Sf exports Impl, so it is `rfl`). The unchanged-helper bridge Sb ↔ Sf is 107 lines (Bridge.lean), used only by FS.

BS/FS uses Lib?
- BS: no. It uses only `Sb_get_bound_no_shift` definitions and lemmas proved in BS.lean, with no Lib theorem and no Bridge.
- FS: yes, but only syntactic and basic lemmas:
  - `Lib.tcl`, `Lib.tcl_mono`;
  - the `Lib.tshift_*`/`Lib.tsubst_*` equation lemmas;
  - `Lib.getBound_ebound_succ`, `Lib.getVar_ebound`;
  - `Lib.pstep_{abs,tabs,app,tapp}_some`.

  It uses no typing relations, weakening, narrowing or preservation.
- FC modulo fuel: `Lib.pstep_preserves_mod_fuel`. FC as written: `Lib.FuelCounterexample.deepArr`.

axioms:
- 'BS' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'FC_refuted' depends on axioms: [propext]
- 'FC_mod_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'fcWitnessN_998_prop_base' depends on axioms: [propext]
- 'FS_step' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'FS_checker_refuted' depends on axioms: [propext]
- 'FS_refuted' depends on axioms: [propext]
- 'FS_restricted' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'member_sub_boundsOpen' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'prop_eq_of_boundsClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'boundsOpen_agree' depends on axioms: [propext]
- 'masked_witness' depends on axioms: [propext]
- 'miss_witness' depends on axioms: [propext]
- 'reduct_side_witness' depends on axioms: [propext]
- 'collateral_witness' depends on axioms: [propext]

what was hard:
- BS needs a general argument, not a witness. I avoided computing the reduct's type in full. Only its constructors along one path matter, because `subCheck` is an `&&` at every `Arr`/`All` and fuel exhaustion also gives `false`. So BS reduces to one leaf per case.
- The two shapes of the result type, `E[k := X]` for an arrow bound and `E[k+1 := X↑][0 := c']` against `E[0 := c][k+1 := X↑]` for a `∀` bound, are both handled by a variable map `tmap` (`tsubst_eq_tmap`, `tmap_tmap`) and one polarity walk (`tmap_leaf`). Its orientation flips with the polarity, and it carries an environment invariant: `Y`'s bound stays at index `d`, and the buggy `getBound` returns it unshifted.
- The overlapping matches of `subCheck`/`pstep` needed case splits on the right-hand constructor and the `pstep.eq_*` lemmas.
- An exact footprint for FS is out of reach without replaying the checker (masking). The clean result is therefore a sufficient condition with a full factoring lemma. `reduct_side_witness` shows that the factoring cannot be replaced by pair equality.
