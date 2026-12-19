# System F: bug-quantification proofs

This branch adds, on top of `correctness-proofs` (the correct-code library `EtnaLean/SystemF/Lib/`):

```
EtnaLean/SystemF/Variants/   Sf (exports the base code SystemF.Impl), Sb_<m> (the marauders variant m, generated
                             and checked against `marauders set m`), SpecLib*/Spec* over each
EtnaLean/SystemF/Claims/<m>/ per mutant: Pred.lean (the blind predicate b, imported verbatim), the proofs,
                             Axioms.lean (#print axioms of every main theorem), CLAIMS.md
```

Build: `lake build` (all targets). Axioms: `lake lean EtnaLean/SystemF/Claims/<m>/Axioms.lean`.

**Method** (as for BST/RBT/STLC in Part I): one fresh blind author per mutant writes `member` (b) from a packet that
holds only the buggy code, the property and a checker population (no fixed code, no mutant description; authors run
outside any project directory and their tool calls are audited: no access outside the packet). The type checker is
part of the code under test here, so `Valid` and `P` use the buggy checker; `member` may call it only on the input,
its subterms and the environments of the input's own binders (each OUTCOME.md says whether it does). Claims:
**BS** `Valid x → b x → ¬P x`; **FC** `Valid x → b x → Pf x`; **FS** over the code under test, the pair
(`pstep`, `getTyp 40`), reported as FS-step and FS-checker.

## Results (19 mutants)

- **b**: 19/19 **partial** on the checker population (~30k valid inputs each; misses 13/32 .. 1199/3227).
  As in STLC, parallel reduction under binders keeps a non-simulating b from being exact. Boundary case: not in the
  exact-b headline numbers.
- **BS**: 19/19 **PROVED**.
- **FC**: 19/19 **REFUTED as written** (fuel witnesses: `getTyp 40` accepts deep annotations that the reduct check
  `typeCheck` at fuel 1000 cannot finish) and **RESTRICTED (modulo fuel)**, from `Lib.pstep_preserves_mod_fuel`.
- **FS**: refuted for all 19. FS-step is refuted for 18 (trivially proved for `get_bound_no_shift`, which only changes
  `getBound`); FS-checker is refuted where the mutation reaches the checker (`tshift_*`, `tsubst_*`,
  `get_bound_no_shift`) and trivially proved otherwise.
- **FS quantified**: one-sided (sufficient) pure-input footprints with factoring lemmas; an exact footprint would
  replay `pstep` (control-flow), so none is claimed.
- Size: 30,104 lines of claims (per mutant 782–2,634, median 1,621). Every theorem's axioms are within
  {propext, Classical.choice, Quot.sound}; no sorry/native_decide/axiom.

| mutant | b misses / ¬P | b uses checker | lines |
|---|---|---|---|
| `get_bound_no_shift` | 236 / 651 | no | 1683 |
| `shift_abs_no_incr` | 127 / 259 | yes | 1621 |
| `shift_typ_tabs_no_incr` | 122 / 272 | no | 1781 |
| `shift_var_all` | 60 / 259 | yes | 2634 |
| `shift_var_no_incr` | 30 / 63 | no | 1422 |
| `subst_abs_no_incr` | 1199 / 3227 | yes | 1928 |
| `subst_abs_no_shift` | 35 / 63 | yes | 1046 |
| `subst_tabs_no_shift` | 13 / 32 | no | 1170 |
| `subst_typ_tabs_no_incr` | 638 / 2436 | yes | 1721 |
| `subst_typ_tabs_no_shift` | 44 / 156 | no | 1934 |
| `subst_var_flip` | 474 / 5546 | no | 861 |
| `subst_var_no_decr` | 425 / 5497 | no | 782 |
| `tshift_all_no_incr` | 53 / 118 | no | 1886 |
| `tshift_tvar_all` | 188 / 392 | no | 2379 |
| `tshift_tvar_no_incr` | 581 / 1193 | no | 2326 |
| `tsubst_all_no_tshift` | 157 / 312 | no | 1452 |
| `tsubst_tvar_flip` | 225 / 1936 | yes | 1017 |
| `tsubst_tvar_no_shift` | 221 / 1898 | yes | 847 |
| `tsubst_tvar_over_shift` | 32 / 64 | yes | 1614 |

Audit flags (reported, not filtered): `subst_var_flip`'s b counts λs that "survive the step" (close to abstract
counting of what `pstep` keeps); the predicates marked "uses checker" call the (buggy) type checker on the input.
