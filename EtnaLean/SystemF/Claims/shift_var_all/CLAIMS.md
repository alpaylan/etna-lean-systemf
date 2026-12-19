# SystemF/shift_var_all claims

b: some position that `pstep` keeps in place holds a β-redex `(λ:T. b) a` where (1) the body `b`
uses the redex variable under d ≥ 1 of its own λs, (2) the argument `a` applies one of its own
bound variables, `App (Var k) _` or `TApp (Var k) _` with k below a's λs, and (3) the binder that
index k+d names (a's λs from the use outward, then the d λs of `b` above the substituted
occurrence) has an annotation that cannot be applied that way and still cannot after the step:
`Top`; `All` (term application) / `Arr` (type application); or a type variable whose bound chain
ends in the wrong head, or ends in `Top` through kept binders, or reaches a binder a type redex
instantiates with `Top` (`wrongHead`).
uses checker: yes (promoteTVar and getBound, only on the input's own annotations, in environments built by walking the input's own binders with EVar/EBound)
mutation touches: step only. It changes the `Var` case of the term shift `shift`, which only
`subst` (so only `pstep`) calls. The checker (`getTyp`, `typeCheck`, `subCheck`, `promoteTVar`,
`getVar`, `getBound`, `wf*`) and the type operations (`tshift`, `tsubst`, `shiftTyp`, `substTyp`)
are equal to the base code's (`Bridge.lean`: `getTyp_eq`, `typeCheck_eq`, …, by `funext` and
induction).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `claim_BS` (`bs_proved`, `BS.lean`) | Every valid member's buggy reduct `sRed x.t` is untypeable at any fuel. So `typeCheck` (fuel 1000) rejects it, and if `pstep` returned `none` the input itself would be untypeable. |
| FC as written | REFUTED | `claim_FC_refuted` (`fc_as_written_refuted`, `fcFuelWitness 999`) | Fuel witness: `(λf:Top. λg:deepArr 999. f) (ΛX<:(∀Y<:Top. Y). λx:X. x [Top])`. It is valid and a member: the captured binder's annotation `deepArr 999` is an `Arr`, applied to a type. The base reduct's final `subCheck 1000` runs out of fuel on `deepArr 999 <: deepArr 999`. `fc_fuelWitness_998_holds`: at size 998, Pf holds. Checked by `decide`. |
| FC modulo fuel | RESTRICTED | `claim_FC_mod_fuel` (`fc_mod_fuel`) | Comes from `Lib.pstep_preserves_mod_fuel` and holds for every input, so b plays no role. `Sf.getTyp` / `Sf.pstep` are `Impl`'s (Sf exports Impl). `Lib.typeCheckN n` is `Impl.typeCheck` at fuel n. Without the restriction it is REFUTED (row above). |
| FC under a fuel hypothesis (optional) | not attempted | — | — |
| FS-step | REFUTED | `claim_FS_step_refuted` (`fsWitness`, `decide`) | `(λf:Top. λy:Top. f) (λz:Top. z)`, 9 nodes: valid, not a member. Buggy reduct `λy:Top. λz:Top. y`, base reduct `λy. λz. z`. |
| FS-checker | PROVED (trivial) | `claim_FS_checker` (`fs_checker`) | **Trivial component**: `Sb.getTyp = Sf.getTyp` for every input, because the checker never calls `shift`. Not evidence about b. |
| FS (conjunction) | REFUTED | `claim_FS_refuted` | Same witness as FS-step. |
| FS quantified | sufficient pure footprint (not exact) | `claim_FS_footprint_sufficient`, `claim_FS_member_not_argsClosed`, `claim_FS_footprint_not_exact`, `claim_FS_collateral`, `claim_FS_miss`, `claim_P_factoring`, `claim_P_iff_Pf_of_argsClosed` | See the notes below the table. |

FS quantified, in detail:

- **The footprint `r = argsClosed`.** It is a pure input condition: the argument of every β-redex
  (at any position) uses no variable bound by its own λs (`noLocal 0`). For every input,
  `argsClosed x.t → Sb x = Sf x`, both the step and the checker.
- **`b ⊆ ¬r`** is proved.
- **The footprint is not exact.** `(λf:Top. f) (λz:Top. z)` is not `argsClosed`, yet both codes
  step it alike. I found no clean exact footprint: the step is parallel, so inner redexes can
  move occurrences under λs and substitutions can coincide, and an exact `r` would replay
  `pstep`. I gave no control-flow footprint.
- **`¬r ∖ b`** contains:
  - **collateral changes**: `fsWitness`, where the step differs and P holds;
  - **predicate incompleteness**: `missWitness` = `ΛX<:Top. (λf:X→X. λ_:Top. f) (λx:X. x)`, where P fails and b misses it.
- **Factoring lemma.** P reads the step through the checker of the code under test, which is the
  base checker. So `P x ↔ stepOK x.t (Sb.pstep x.t)` and `Pf x ↔ stepOK x.t (Sf.pstep x.t)`, with
  the same `stepOK`. There are no reduct-side checker differences, and `P x ↔ Pf x` on
  `argsClosed` inputs.

effort: BS 1752 lines (BSRobust 272, BSEnv 374, BSSyntax 407, BSWit 280, BSWalk 219, BS 200) plus
about 40 lines of `Red.lean` (`sRed` equations). FS (+ quant) 402 lines (`FS.lean`) plus about 38
lines of `Red.lean` (`fRed` equations). Bridge 100 lines (`Bridge.lean`: the buggy checker and type
operations equal `Impl`'s; `Sf = Impl` needs no bridge). FC 43 lines. Claims/Axioms 105 lines.

BS/FS uses Lib?
- BS: yes, the basic layer only. From `Lib/Rel.lean` it uses the fuel-free `Typed` / `Sub` /
  `Promote`, `typed_of_getTyp` and `promote_of_promoteTVar`. From `Lib/Typ.lean` it uses the
  de Bruijn algebra (`tshift_tshift`, `tshift_tsubst_ge`, `tsubst_tshift_cancel`,
  `tsubst_tshift_zero`). It also uses the equation lemmas of `Lib/Env`, `Lib/Shift`, `Lib/Subst`.
  It uses none of transitivity, narrowing, substitution or preservation (`SubTrans`, `Subst`'s
  theorems, `Preserve`).
- FS: no. It uses only the definitions, the bridge and `pstep`'s equation lemmas.
- FC modulo fuel: `Lib.pstep_preserves_mod_fuel`.

axioms:
```
claim_BS: [propext, Classical.choice, Quot.sound]
claim_FC_refuted: [propext]
fc_fuelWitness_998_holds: [propext]
claim_FC_mod_fuel: [propext, Classical.choice, Quot.sound]
claim_FS_step_refuted: [propext]
claim_FS_checker: [propext, Quot.sound]
claim_FS_refuted: [propext]
claim_FS_footprint_sufficient: [propext, Quot.sound]
claim_FS_member_not_argsClosed: [propext, Quot.sound]
claim_FS_footprint_not_exact: [propext]
claim_FS_collateral: [propext]
claim_FS_miss: [propext]
claim_P_factoring: [propext, Quot.sound]
claim_P_iff_Pf_of_argsClosed: [propext, Quot.sound]
```

what was hard: BS needs an ill-typedness witness that survives the rest of the parallel step. I
built it from a few pieces:
- **`WitL`.** A site `App (Var k) _` / `TApp (Var k) _` whose variable has a `Robust`ly wrong head
  and is bound locally. It is carried bottom-up through `substTyp` (outer type redexes),
  `shiftTyp`, `subst` of an unused binder, and `TopAt` placement (redexes whose body uses its
  variable under no λ, b's `topUse`).
- **`Robust`, two halves.**
  - Chain-to-`All`/`Arr` without well-formedness. This survives instantiation by a subtype of the
    bound (`HeadSub`, from `Sub`).
  - `TopChain` over abstract flags of the type binders. These record which binders a type redex
    will instantiate, and with `Top` or not.
- **Well-formedness-free environment relations** (`VIns`, `BIns`, `TSub`, `JEnv`, `AEnv`). The
  library's `InsV`/`InsB`/`SubstB` require well-formed bindings, which the reduct's environments do
  not obviously have. A type-variable renaming structure (`TRen`) carries chains and flags along.
- **The argument walk.** b's `capturedWrong` index `k + |bs|` must be the index that the buggy
  shift produces. The carried argument is `trm d m 0 (sRed a)` = d buggy shifts after m
  `shiftTyp 0`. For this, `subst` has to commute with `shiftTyp` and `substTyp` (it does, because
  the buggy shift is uniform), while `subst ∘ subst` does not commute. Inner term redexes are
  therefore handled by placement, not by commutation.
