# etna-lean-systemf

System F with subtyping (F<:) property-based testing workload for
[Etna](https://github.com/alpaylan/etna-cli) (Lean 4, [Plausible](https://github.com/leanprover-community/plausible)
and [Basalt](https://github.com/hgoldstein95/basalt)).

A native Lean 4 port (no extraction) of ETNA's System F workload: github.com/jwshii/etna,
`workloads/Coq/SystemF` (line-by-line port, via etna-rocq-systemf: `Src/Impl.v`, `Src/Spec.v`,
`Strategies/BespokeGenerator.v`, except that `getBound` shifts the bound it returns, as the Haskell
and Racket workloads do; Rocq's version is a mutant, see below), with a second bespoke generator
ported from the Racket workload (etna-racket-systemf, `src/Generation.rkt`). Types and terms use de Bruijn indices for both term
and type variables. The shared runner, test loop and property combinators come from
[etna-lean-lib](https://github.com/alpaylan/etna-lean-lib).
One more strategy, in the `basalt/` subpackage, runs the same properties under a Basalt generator
([Basalt strategy](#basalt-strategy)).
Part of [ephyra](https://github.com/datadog-labs/ephyra) (bug quantification).

## Usage

```
etna experiment create my-exp
etna workload add https://github.com/alpaylan/etna-lean-systemf
```

This needs etna-cli 0.2.1 or later.

By hand (Lean `v4.36.0` via elan):

```
lake build
lake exe etna list
lake exe etna SystemF active <property|all> <strategy> [--seed N] [--size N] [--attempts N]
                [--shrink] [--shrink-steps N]
```

The runner prints one JSON line per (property, strategy) run: `variant`, `property`,
`strategy`, `seed`, `size`, `attempts`, `tests`, `discards`, `gen_errors`, `status` (etna-cli's
`FoundBug`, `GaveUp` or `Passed`), `foundbug`, `time_s`, `counterexample` (the inputs' `repr`s, or
`null`), and with `--shrink` also `shrunk`: the counterexample greedily shrunk (only candidates that
still fail are kept, so it is a failing input). Runs are deterministic per seed, and `--shrink` does
not change the run itself.

Shrinking: `Typ` uses Plausible's derived `Shrinkable`; `Term` has a hand-written one in
`Strategies.lean` with the derived shrinker's candidates (each `Term` field, then each field shrunk in
place). The shrunk witnesses are 172-597 bytes (the unshrunk counterexamples up to 6.8 KB), so no
type-directed candidates were needed (unlike STLC's).

### Mutants

Mutants are [marauders](https://github.com/alpaylan/marauders) variations in
`EtnaLean/SystemF/Impl.lean` (Lean syntax: `/-| name -/` starts a variation and is followed by the
correct code, `/-|| m -/` introduces variant `m` whose code sits in a `/-|` ... `-/` comment, and
`/- |-/` ends the variation). The workload has a single runner variant, **`active`**: whatever code
is currently active in `Impl.lean`. The correct code is active in the checked-in file.

```
marauders list                        # 12 variations, 19 mutants
marauders set subst_var_flip          # activate a mutant in place
lake build && lake exe etna SystemF active all bespoke
marauders reset                       # back to the correct code
```

etna-cli does the same: it runs marauders `reset_all` + `set_variant` for the task's mutation,
then the build steps (`lake build`), then the `solve` step (for the Plausible strategies:
`lake exe etna SystemF active ${property} ${strategy} --seed ${seed}`, run in `${workload_path}`;
for `basaltTypedSized` see [Basalt strategy](#basalt-strategy)).

As in Rocq, the type checker (`getVar`, `getBound`, `promoteTVar`, `subCheck`, `getTyp`,
`typeCheck`) is part of `Impl.lean` and calls `tshift` and `tsubst`, so under a `tshift_*` or
`tsubst_*` mutant the type checker that judges the properties is mutated too.

### `getBound`: the one difference from Rocq

Rocq's `getBound` (`Src/Impl.v`) returns a type variable's bound unshifted, i.e. in the
environment where the variable was bound rather than in the environment of the lookup (`getVar`
does shift a variable's type past the type binders after it). ETNA's Haskell FSUB workload
(github.com/jwshii/etna, `workloads/Haskell/FSUB/src/Util.hs`) and Racket workload
(`src/Util.rkt`) shift it (`tshift 0` at every `EBound` on the way out), and the base code here
follows them. With Rocq's `getBound` the correct code fails both properties: in the environment
`[A<:Top, B<:Top→A]` it reads `B`'s bound as `Top→B`, so it accepts `ΛA. ΛB<:(Top→A). λb:B. b b`
at type `B→B`, and after the type beta step the reduct has type `B→Top`, which is not a subtype
of `B→B`. For example `TApp (TAbs Top (TAbs (Arr Top (TVar 0)) (Abs (TVar 0) (App (Var 0) (Var 0))))) Top`
(13 type and term nodes; an exhaustive search over closed terms with in-scope indices finds no
smaller failing one) gives `SinglePreserve` and `MultiPreserve` `some false`. Rocq's `getBound` is
kept as a 19th mutant, `get_bound_no_shift`.

## Contents

```
EtnaLean/SystemF/Base.lean        Typ, Term, Env, Ctx (shared by the correct code and every mutant)
EtnaLean/SystemF/Impl.lean        tshift, shift, shiftTyp, tsubst, subst, substTyp, pstep, multistep,
                                  the type checker, with the 19 mutants
EtnaLean/SystemF/SpecLib.lean     mtypeCheck, sizeF (Spec.v's helpers)
EtnaLean/SystemF/Props.lean       the properties' record
EtnaLean/SystemF/Spec.lean        SinglePreserve, MultiPreserve (over the active Impl)
EtnaLean/SystemF/Strategies.lean  bespoke, bespokeRecursive and typeBased generators, the property tests
EtnaLean/SystemF/Registry.lean    the workload value for the runner (variant `active`)
Main.lean                         the runner (`Etna.runMain [SystemF.workload]`)
etna.toml, steps.json, marauder.toml   Etna metadata
results/systemf-seed0.jsonl       the seed-0 campaign (below)
basalt/                           the Basalt strategy (a separate Lake package; "Basalt strategy")
  BasaltSystemF/Gen.lean          the generator
  BasaltSystemF/Props.lean        the properties as Basalt properties
  BasaltSystemF/Main.lean         the runner `etna_basalt`
results/systemf-basalt-seed0.jsonl   the Basalt strategy's campaign
```

- **Properties**: `SinglePreserve` (one parallel reduction step `pstep` preserves the type, up to
  subtyping) and `MultiPreserve` (40 steps of `multistep pstep` do). The input's type is
  `getTyp 40 Empty t`; inputs that do not type-check are discarded. The reduct is checked by
  `typeCheck Empty t' ty` (`getTyp 1000`, then `subCheck 1000 _ ty' ty`); a term with no reduct
  passes.
- **Strategies**:
  - `bespoke`: `BespokeGenerator.v`'s `gSized` (`genExactTyp 5 Empty`, then a closed term of that
    type from `genExactTerm 5 Empty`, by backtracking over introductions, variables, applications
    and type applications). Ported as written, including two Rocq definitions that make parts of it
    constant: `frequency_` filters out every weight (`fst ia < 0`), so it always returns its
    default, and `genCand` uses Coq's `if` on a list (`then` for `[]`), so with
    `fetchCandidateTyps _ = [Top]` the `genReplace` branch always fails.
  - `bespokeRecursive`: the Racket workload's `gen:term` (`gen:exact-typ 4 Empty`, then
    `gen:exact-term 4 Empty`). It is the same algorithm except that (1) it builds the body of an
    `Abs` / `TAbs` introduction with the full recursive generator (`gen:exact-term (n - 1)`; Rocq:
    `genExactTerm0`, introductions and variables only), (2) `gen:exact-typ0` returns
    `Arr (TVar i) (TVar i)` when a type variable is bound, (3) its candidate and replacement
    generators (`fetch-candidate-typs`, `gen:cand`, `gen:replace-typ`) are the working versions,
    and (4) its sizes are 4 and 4 (Rocq: 5 and 5). Each difference is noted in `Strategies.lean`
    (`Racket.*`, `TermAlgorithm.recursiveBodies`).
  - `basaltTypedSized`: a Basalt generator, in the `basalt/` subpackage
    ([Basalt strategy](#basalt-strategy)).
  - `typeBased`: derived `Arbitrary` for `Typ` and `Term` (the Rocq workload has no type-based
    generator for System F; this is the naive baseline STLC has). Almost no derived term is closed
    and well-typed (3 of 10^5 at seed 0), so it finds nothing.

  Neither bespoke generator calls the implementation under test: they use their own copy of the
  correct `tshift`, so the inputs do not depend on the active mutant.
- **Mutations** (19): `tshift_tvar_all`, `tshift_tvar_no_incr`, `tshift_all_no_incr`,
  `shift_var_all`, `shift_var_no_incr`, `shift_abs_no_incr`, `shift_typ_tabs_no_incr`,
  `tsubst_tvar_flip`, `tsubst_tvar_no_shift`, `tsubst_tvar_over_shift`, `tsubst_all_no_tshift`,
  `subst_var_flip`, `subst_var_no_decr`, `subst_abs_no_shift`, `subst_abs_no_incr`,
  `subst_tabs_no_shift`, `subst_typ_tabs_no_incr`, `subst_typ_tabs_no_shift` (Rocq's names;
  the Racket workload calls `tsubst_all_no_tshift` `tsubst_all_no_shift`), and
  `get_bound_no_shift` (Rocq's `getBound`, see above).

## Campaign results

`results/systemf-seed0.jsonl`: every (variant, property, Plausible strategy), seed 0, size 10, 10^5 attempts,
with `--shrink` (120 runs; the `variant` field is the activated mutant, `base` for the correct code;
each mutant ran as `active` after `marauders set`). The Basalt strategy's campaign is in
[Basalt strategy](#basalt-strategy).

- **Base code**: `bespoke` and `bespokeRecursive` pass both properties at 10^5 tests (and at 10^6,
  seed 0, not in the file); `typeBased` passes both with 3 tests and 99,997 discards.
- **`bespokeRecursive`** finds **36/38** (mutation, property) pairs, all but `get_bound_no_shift`'s
  two (median 45.5 tests to the failure, at most 11,196, all under 0.3 s).
- **`bespoke`** finds **20/38**: the 10 mutants `tshift_tvar_all`, `tshift_all_no_incr`,
  `shift_var_all`, `shift_abs_no_incr`, `shift_typ_tabs_no_incr`, `tsubst_tvar_flip`,
  `tsubst_tvar_over_shift`, `subst_var_flip`, `subst_abs_no_incr`, `subst_typ_tabs_no_incr`, under
  both properties (median 31 tests, at most 12,761). It does not find the other 8 (`tshift_tvar_no_incr`,
  `shift_var_no_incr`, `tsubst_tvar_no_shift`, `tsubst_all_no_tshift`, `subst_var_no_decr`,
  `subst_abs_no_shift`, `subst_tabs_no_shift`, `subst_typ_tabs_no_shift`) at 10^5 tests, nor at
  10^6 (seed 0), nor `get_bound_no_shift`.
- **`typeBased`** finds **0/38**.
- **`get_bound_no_shift`** is found by no Plausible strategy, at 10^5 tests nor (`bespoke`,
  `bespokeRecursive`) at 10^6 (seed 0). `basaltTypedSized` finds it at 10^7 attempts.

Why `bespoke` misses 8 mutants: Rocq's `genExactTerm` builds the bodies of `Abs` and `TAbs` with
`genExactTerm0`, which has no applications, so every `App` and `TApp` it generates is outside every
binder, and every redex's argument (a term or a type) is closed. The 8 mutants only misbehave on an
open argument or on a variable bound outside the redex (a missing shift of the argument, a missing
decrement of the outer variables, or `getVar` not shifting a type past a type binder), so `bespoke`
cannot trigger them (inherited from Rocq). They are not equivalent to the correct code: Racket's
generator, which recurses into binder bodies and so builds redexes with open arguments, finds each
of them, and small hand-made terms also fail on each (for example `Abs Top (App (Abs Top (Var 1)) (Var 0))`
for `subst_var_no_decr`). For comparison, the Racket workload's published results have both of its
bespoke strategies solving all 18 mutants under both properties.

Why neither bespoke generator finds `get_bound_no_shift`: both build a term of an exact type
(a function at exactly `Arr ty1 ty` for an argument of type exactly `ty1`, a type application whose
argument equals the bound), so their terms type-check without subsumption: `promoteTVar` never has
to follow a type variable's bound and `subCheck` never has to follow one either. `getBound`'s
result is then used only by `wfTyp`, which looks only at whether a bound exists, and the shift does
not change that. Triggering the mutant needs a variable whose type is a type variable used through
its bound (like `b b` with `b : B`, `B <: Top→A` above), which neither generator produces
(`basaltTypedSized` does).

The etna.toml tasks are all 38 (mutation, property) pairs, all active. Each witness is that
campaign row's shrunk counterexample, `bespoke`'s where `bespoke` finds the pair and
`bespokeRecursive`'s otherwise, and for `get_bound_no_shift` the hand-made 13-node term above
(which is also `basaltTypedSized`'s shrunk counterexample; each witness's `note` says which), written as `(arg1 ...)`: the input `repr`s with whitespace
collapsed, each non-atomic one in parentheses (the Rocq workloads' form). Every witness passes both properties on the correct code and fails its property on its
mutant.

`etna.toml` starts with a baseline group (`mutations = []`, both properties, no witnesses), so
etna-cli runs the correct code too. Each mutation group has a `[tasks.injection]` block (`kind =
"marauders"`, the line of the variant's header in `EtnaLean/SystemF/Impl.lean` and the function it
is in) and a `[tasks.bug]` block (the invariant the mutant breaks, and how).

## Basalt strategy

One more strategy, `basaltTypedSized`, runs the same 2 properties (the active `Impl.lean`'s
`Spec.props`, called, not copied) under [Basalt](https://github.com/hgoldstein95/basalt) (commit
`ffca97ec79534b2f75b50058cfb8655a24416920`), a library of random generators for PBT, as
etna-lean-stlc's Basalt strategies do. There is no unbounded `basaltTyped` (STLC has one, below).

**Packaging.** As in etna-lean-stlc: Basalt requires Mathlib (`v4.36.0`) and SplitMix, so it lives in
its own Lake package, `basalt/` (`basalt/lakefile.lean`, its own `lake-manifest.json`, the same pins
as etna-lean-stlc's): it requires this workload (`require «etna-lean-systemf» from ".."`, which
brings etna-lean-lib) and Basalt. The root package does not depend on it and stays Mathlib-free.
There is one Plausible in `basalt/`: etna-lean-lib's (`v4.36.0`) and Mathlib `v4.36.0`'s (`main`)
are the same commit, `054b228`, so nothing is overridden.

**Generator** (`basalt/BasaltSystemF/Gen.lean`). Basalt has no System F example, so this follows its
STLC example (`BasaltExamples/STLC/GenType.lean`: `genType`; `BasaltExamples/STLC/GenTerm.lean`:
`varsWithType`, `genZero`, `genTerm`; MIT license, Copyright (c) 2026 Harrison Goldstein & Ernest
Ng, kept in the file's header), as etna-lean-stlc ports it, extended to System F with subtyping and
bounded by Basalt's sizing combinator as etna-lean-stlc's `genTypeSized` / `genTermSized` are
(`Basalt/Sized.lean`: `Sized.sized` / `Sized.resize`, run with `WithSize` at size 5, `bespoke`'s
depth). The algorithm is ported, not code:

- a type first: `genTypeSized n` over `n` bound type variables is, with probability 1/2, a leaf
  (`Top` or a type variable in scope, uniformly), otherwise `Arr` or `All` (its body over one more
  type variable) of two recursive draws; the closed type is redrawn until it is inhabited (`zero`);
- then a term whose type is a subtype of it, `genTermSized e τ`, uniformly among: the smallest term
  (`genZero`); a variable whose type is below `τ` (`varsBelow`: equal, `τ = Top`, through type
  variables' bounds, arrows); `App e1 e2` at an inhabited argument type `A` drawn by `genTypeSized`,
  `e1` at `Arr A τ` and `e2` at `A`; the introduction form of `τ` (`Abs` / `TAbs` with a recursively
  generated body; for `Top`, a term of a drawn type; none for a type variable); and `TApp e1 S`, with
  a bound `B` drawn by `genTypeSized`, a bound-respecting argument `S <: B` (`genSubtype`: `B`, a
  type variable below `B`, or a structural subtype), and `e1` at `All B T`, where `T` is
  `tshift 0 τ` with some occurrences of `S` replaced by the new type variable (`abstractTyp`), so the
  type application has type `τ`.

At size `k + 1` the recursive calls and drawn types are at size `k`; at size 0 only the smallest
term and a variable remain. Bodies are generated recursively, so redexes have open arguments;
bounds mention outer type variables; and variables are used through their bounds, so `getBound`'s
result is reachable. The generator does not call the implementation under test (it uses the root
package's generator copy of `tshift` and its own copy of the correct `getBound`), so the inputs do
not depend on the active mutant. On the correct code no draw is discarded (0 of 10^6 at seed 0), and
the draws have 28 type and term nodes on average, at most 177 (10^5 draws, seed 0).

Why no unbounded variant: the same generator without the size bound (measured with an earlier
`varsBelow` that did not use arrow subtyping) is critical, as Basalt's STLC one is (one recursive
call expected per draw where no variable fits), and in practice much heavier-tailed: in the first
300 draws (seed 0) the terms average 23,054 type and term nodes, the largest 2,195,135, and on the
correct code 100 attempts took 5.9 s while 300 did not finish in 120 s, nor 1,000 in 600 s (the
time goes to the properties' reduction and type checking of the huge terms). It cannot complete a
10^5 campaign, so it is not registered (STLC's `basaltTyped` passes 10^4 attempts and exceeds 20 GB
at 2·10^4).

Each property draws its one `Term` argument from the generator, then `assume`s on `none` and
`check`s on `some b` (`basalt/BasaltSystemF/Props.lean`).

**Running.** When running standalone, fetch Mathlib's build cache in `basalt/` once before the first
Basalt build (under etna-cli the setup step does it, below); without it Lake builds Mathlib from
source:

```
cd basalt
lake exe cache get
lake build
lake exe etna_basalt SystemF active <property|all> basaltTypedSized [--seed N] [--attempts N]
                     [--shrink] [--shrink-steps N]
```

The JSON line is the root runner's. A run tests the Basalt property at its `IO` interpretation
(SplitMix), the generator reseeded with `SplitMix.ofSeed seed` before each property, so it is
deterministic in its seed and attempt budget. It makes at most `--attempts` attempts (discards
included, default 200000) or stops at the first failure, as the root runner does. `size` is 5,
`gen_errors` is always 0 (a Basalt draw cannot fail), and there is no `--size`. With `--shrink`, the
failing input is drawn again from the generator state saved before the failing attempt and shrunk
with etna-lean-lib's greedy shrinker and the root package's `Shrinkable Term` (the root runner's
`shrunk`).

`steps.json` keys its setup, build and solve steps on the strategy (a `Match` over the tags
`plausible` and `basalt`), as etna-lean-stlc's. For `basaltTypedSized`, setup fetches Mathlib's cache
in `basalt/` once per workload checkout (`"once": true`) and the build runs `lake build` at the root
and then in `basalt/`; for a Plausible strategy both are no-ops beyond the root `lake build`, so a
Plausible experiment never downloads or builds Mathlib. etna-cli builds before each task whose
strategy needs a different build than the last one, so Basalt is built outside the timed solve.
Solve runs `lake exe etna ...` at the root or `lake exe etna_basalt ...` in `basalt/`. This needs
etna-cli 0.2.1 or later (strategy-keyed builds).

**Results.** `results/systemf-basalt-seed0.jsonl`: every (variant, property), seed 0, 10^5 attempts,
with `--shrink` (the `variant` field is the activated mutant, `base` for the correct code), and the
two `get_bound_no_shift` rows rerun at 10^7 attempts.

- Base code: passes both properties at 10^5 tests (and at 10^6, seed 0, not in the file), with no
  discards.
- It finds **36/38** (mutation, property) pairs at 10^5 attempts, the same as `bespokeRecursive`:
  all but `get_bound_no_shift`'s two, including the 8 mutants `bespoke` cannot trigger (median 529
  tests to the failure, at most 61,837 for `subst_tabs_no_shift`, every run under 1.1 s). The shrunk
  counterexamples are 132-760 bytes.
- **`get_bound_no_shift`**: not found at 10^5 attempts (99,876 tests, 124 discards), found under both
  properties at 10^7 attempts after 6,886,410 tests (about 55 s), and shrunk to exactly the hand-made
  13-node witness above (no Plausible strategy finds it at 10^6). The discards show that the
  generator reaches the mutant's `getBound` (on the correct code there are none): the mutant's type
  checker rejects generated terms that the correct one accepts, because they use a bound that the
  missing shift misreads. A failure needs more: such a use, under a type abstraction that a type application then
  instantiates, typed by the mutant at a type the reduct does not have. The smallest one is at the
  generator's full depth (`TApp`, `TAbs`, `TAbs`, `Abs`, `App`, `Var` at sizes 5 to 0), with the
  type application's body abstracting exactly the right occurrence, hence the rarity.

## Proofs

The branch [`correctness-proofs`](https://github.com/alpaylan/etna-lean-systemf/tree/correctness-proofs)
proves what the correct code (no mutant active) satisfies, in `EtnaLean/SystemF/Lib/` (no bug
quantification; `#print axioms` of every theorem in `Lib/Axioms.lean` is within `propext`,
`Classical.choice`, `Quot.sound`):

- **The properties as written are false for the correct code, by fuel alone**
  (`Lib/FuelCounterexample.lean`, checked by `decide`). `getTyp 40` accepts annotations of any depth
  that are never compared, while the reduct is checked by `typeCheck` with fuel 1000:
  `fuelWitness 999` fails both properties and `fuelWitness 998` passes; `innerFuelWitness` runs out
  of fuel inside the reduct's own typing at 1000.
- **Preservation holds modulo fuel** (`Lib/Preserve.lean`): if `getTyp f Empty t = some ty` for any
  fuel `f`, then the reduct of `pstep t`, and of `multistep k pstep t` for any `k`, type-checks at
  `ty` for every fuel `n ≥ N` (`pstep_preserves_mod_fuel`, `multistep_preserves_mod_fuel`); so every
  `some false` of `SinglePreserve` or `MultiPreserve` is a fuel failure
  (`prop_SinglePreserve_false_fuel`, `prop_MultiPreserve_false_fuel`). The proof goes through
  fuel-free `Sub`/`Promote`/`Typed` relations, sound and complete for `subCheck`/`promoteTVar`/
  `getTyp`, with transitivity and narrowing of subtyping (POPLmark 1A) and substitution lemmas;
  about 1,900 lines.
- Before the `getBound` fix above, the properties also failed on the 13-node term in
  [`getBound`](#getbound-the-one-difference-from-rocq), for a real reason: Rocq's checker is unsound.

## Open questions

- **Seeds.** The `solve` step passes etna-cli's per-trial `${seed}`; the campaign in `results/` used
  seed 0 (`--seed 0`), so etna-cli trials do not reproduce the campaign rows unless run with that
  seed by hand.
- **Attempts.** The `solve` step uses the runner's default `--attempts 200000` and relies on
  etna-cli's timeout; the campaign used `--attempts 100000`. A `typeBased` run that finds nothing
  takes about 2 minutes at 10^5 attempts.
- **Base runs.** With no mutation, etna-cli runs the correct code (marauders `reset_all`), which is
  also `active`; no separate base variant exists.
- **Witnesses are not consumed yet:** no `test`/`shrink` capability reads them.
