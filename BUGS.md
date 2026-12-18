# systemf-lean — Injected Bugs

System F with subtyping property-based testing workload (Lean 4, Plausible and Basalt).

Total mutations: 19

## Bug Index

| # | Variant | Name | Location | Injection | Fix Commit |
|---|---------|------|----------|-----------|------------|
| 1 | `get_bound_no_shift` | `get_bound_no_shift` | `EtnaLean/SystemF/Impl.lean:247` | `marauders` | — |
| 2 | `shift_abs_no_incr` | `shift_abs_no_incr` | `EtnaLean/SystemF/Impl.lean:70` | `marauders` | — |
| 3 | `shift_typ_tabs_no_incr` | `shift_typ_tabs_no_incr` | `EtnaLean/SystemF/Impl.lean:87` | `marauders` | — |
| 4 | `shift_var_all` | `shift_var_all` | `EtnaLean/SystemF/Impl.lean:58` | `marauders` | — |
| 5 | `shift_var_no_incr` | `shift_var_no_incr` | `EtnaLean/SystemF/Impl.lean:62` | `marauders` | — |
| 6 | `subst_abs_no_incr` | `subst_abs_no_incr` | `EtnaLean/SystemF/Impl.lean:151` | `marauders` | — |
| 7 | `subst_abs_no_shift` | `subst_abs_no_shift` | `EtnaLean/SystemF/Impl.lean:147` | `marauders` | — |
| 8 | `subst_tabs_no_shift` | `subst_tabs_no_shift` | `EtnaLean/SystemF/Impl.lean:160` | `marauders` | — |
| 9 | `subst_typ_tabs_no_incr` | `subst_typ_tabs_no_incr` | `EtnaLean/SystemF/Impl.lean:175` | `marauders` | — |
| 10 | `subst_typ_tabs_no_shift` | `subst_typ_tabs_no_shift` | `EtnaLean/SystemF/Impl.lean:179` | `marauders` | — |
| 11 | `subst_var_flip` | `subst_var_flip` | `EtnaLean/SystemF/Impl.lean:133` | `marauders` | — |
| 12 | `subst_var_no_decr` | `subst_var_no_decr` | `EtnaLean/SystemF/Impl.lean:138` | `marauders` | — |
| 13 | `tshift_all_no_incr` | `tshift_all_no_incr` | `EtnaLean/SystemF/Impl.lean:47` | `marauders` | — |
| 14 | `tshift_tvar_all` | `tshift_tvar_all` | `EtnaLean/SystemF/Impl.lean:34` | `marauders` | — |
| 15 | `tshift_tvar_no_incr` | `tshift_tvar_no_incr` | `EtnaLean/SystemF/Impl.lean:38` | `marauders` | — |
| 16 | `tsubst_all_no_tshift` | `tsubst_all_no_tshift` | `EtnaLean/SystemF/Impl.lean:121` | `marauders` | — |
| 17 | `tsubst_tvar_flip` | `tsubst_tvar_flip` | `EtnaLean/SystemF/Impl.lean:101` | `marauders` | — |
| 18 | `tsubst_tvar_no_shift` | `tsubst_tvar_no_shift` | `EtnaLean/SystemF/Impl.lean:106` | `marauders` | — |
| 19 | `tsubst_tvar_over_shift` | `tsubst_tvar_over_shift` | `EtnaLean/SystemF/Impl.lean:111` | `marauders` | — |

## Property Mapping

| Variant | Property | Witness(es) |
|---------|----------|-------------|
| `get_bound_no_shift` | `SinglePreserve` | `((SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Arr (SystemF.Typ.Top) (SystemF.Typ.TVar 0)) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.App (SystemF.Term.Var 0) (SystemF.Term.Var 0))))) (SystemF.Typ.Top)))` |
| `get_bound_no_shift` | `MultiPreserve` | `((SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Arr (SystemF.Typ.Top) (SystemF.Typ.TVar 0)) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.App (SystemF.Term.Var 0) (SystemF.Term.Var 0))))) (SystemF.Typ.Top)))` |
| `shift_abs_no_incr` | `SinglePreserve` | `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 4))))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` |
| `shift_abs_no_incr` | `MultiPreserve` | `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 4))))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` |
| `shift_typ_tabs_no_incr` | `SinglePreserve` | `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 4))))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` |
| `shift_typ_tabs_no_incr` | `MultiPreserve` | `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 4))))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` |
| `shift_var_all` | `SinglePreserve` | `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 4))))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` |
| `shift_var_all` | `MultiPreserve` | `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 4))))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` |
| `shift_var_no_incr` | `SinglePreserve` | `((SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 3)))))) (SystemF.Term.Var 0))))` |
| `shift_var_no_incr` | `MultiPreserve` | `((SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 3)))))) (SystemF.Term.Var 0))))` |
| `subst_abs_no_incr` | `SinglePreserve` | `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` |
| `subst_abs_no_incr` | `MultiPreserve` | `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` |
| `subst_abs_no_shift` | `SinglePreserve` | `((SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 3)))))) (SystemF.Term.Var 0))))` |
| `subst_abs_no_shift` | `MultiPreserve` | `((SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 3)))))) (SystemF.Term.Var 0))))` |
| `subst_tabs_no_shift` | `SinglePreserve` | `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 1)))) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` |
| `subst_tabs_no_shift` | `MultiPreserve` | `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.App (SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)) (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 2) (SystemF.Typ.TVar 2))) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 1))))) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 1) (SystemF.Term.Var 0))))))` |
| `subst_typ_tabs_no_incr` | `SinglePreserve` | `((SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))) (SystemF.Typ.Top)))` |
| `subst_typ_tabs_no_incr` | `MultiPreserve` | `((SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))) (SystemF.Typ.Top)))` |
| `subst_typ_tabs_no_shift` | `SinglePreserve` | `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 1) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0))))) (SystemF.Typ.TVar 0))))` |
| `subst_typ_tabs_no_shift` | `MultiPreserve` | `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 1) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0))))) (SystemF.Typ.TVar 0))))` |
| `subst_var_flip` | `SinglePreserve` | `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.TVar 0)) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 1))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` |
| `subst_var_flip` | `MultiPreserve` | `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.TVar 0)) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 1))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` |
| `subst_var_no_decr` | `SinglePreserve` | `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)) (SystemF.Term.Var 1)) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0))))))` |
| `subst_var_no_decr` | `MultiPreserve` | `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 2))) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0))))))` |
| `tshift_all_no_incr` | `SinglePreserve` | `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 4))))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` |
| `tshift_all_no_incr` | `MultiPreserve` | `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 4))))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` |
| `tshift_tvar_all` | `SinglePreserve` | `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Var 2))))) (SystemF.Term.TApp (SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))) (SystemF.Typ.Top))))` |
| `tshift_tvar_all` | `MultiPreserve` | `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Var 2))))) (SystemF.Term.TApp (SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))) (SystemF.Typ.Top))))` |
| `tshift_tvar_no_incr` | `SinglePreserve` | `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 1))))) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)))))` |
| `tshift_tvar_no_incr` | `MultiPreserve` | `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 1))))) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)))))` |
| `tsubst_all_no_tshift` | `SinglePreserve` | `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 3) (SystemF.Term.Var 0)))))) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)))))` |
| `tsubst_all_no_tshift` | `MultiPreserve` | `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 3) (SystemF.Term.Var 0)))))) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)))))` |
| `tsubst_tvar_flip` | `SinglePreserve` | `((SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Var 1)))))) (SystemF.Typ.Top)))` |
| `tsubst_tvar_flip` | `MultiPreserve` | `((SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Var 1)))))) (SystemF.Typ.Top)))` |
| `tsubst_tvar_no_shift` | `SinglePreserve` | `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TApp (SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 1) (SystemF.Term.Var 0)))) (SystemF.Typ.TVar 0)) (SystemF.Typ.TVar 0))))` |
| `tsubst_tvar_no_shift` | `MultiPreserve` | `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TApp (SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 1) (SystemF.Term.Var 0)))) (SystemF.Typ.TVar 0)) (SystemF.Typ.TVar 0))))` |
| `tsubst_tvar_over_shift` | `SinglePreserve` | `((SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Var 1)))))) (SystemF.Typ.Top)))` |
| `tsubst_tvar_over_shift` | `MultiPreserve` | `((SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Var 1)))))) (SystemF.Typ.Top)))` |

## Framework Coverage

| Property | bespoke | bespokeRecursive | typeBased | basaltTypedSized |
|----------|--------:|-----------------:|----------:|-----------------:|
| `SinglePreserve` | ✓ | ✓ | ✓ | ✓ |
| `MultiPreserve` | ✓ | ✓ | ✓ | ✓ |

## Bug Details

### 1. unnamed

- **Property**: `SinglePreserve`, `MultiPreserve`

### 2. get_bound_no_shift

- **Variant**: `get_bound_no_shift`
- **Location**: `EtnaLean/SystemF/Impl.lean:247` (inside `SystemF.Impl.getBound`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Arr (SystemF.Typ.Top) (SystemF.Typ.TVar 0)) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.App (SystemF.Term.Var 0) (SystemF.Term.Var 0))))) (SystemF.Typ.Top)))` — hand-made (no strategy finds it in 10^5 tests at seed 0; basaltTypedSized finds it at seed 0 in 6,886,410 tests and shrinks it to this term); one of the 6 smallest failing closed terms (13 type and term nodes, exhaustive search)
  - `((SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Arr (SystemF.Typ.Top) (SystemF.Typ.TVar 0)) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.App (SystemF.Term.Var 0) (SystemF.Term.Var 0))))) (SystemF.Typ.Top)))` — hand-made (no strategy finds it in 10^5 tests at seed 0; basaltTypedSized finds it at seed 0 in 6,886,410 tests and shrinks it to this term); one of the 6 smallest failing closed terms (13 type and term nodes, exhaustive search)
- **Invariant violated**: getBound e x must return type variable x's bound shifted into e (tshift 0 once per EBound from where it was bound out to e, as getVar shifts a variable's type), so that promoteTVar and subCheck chase bounds that refer to the right binders, and the type checker accepts only terms whose reducts keep their type.
- **How the mutation triggers**: Rocq's getBound (Impl.v), which returns the bound unshifted, in the environment where it was bound: a bound that mentions an outer type variable is read one binder too close per type binder in between. In env [A<:Top, B<:Top→A] it reads B's bound as Top→B, so the checker accepts ΛA. ΛB<:(Top→A). λb:B. b b at type B→B; instantiating A renumbers the bounds and the reduct gets type B→Top, not a subtype of B→B.

### 3. shift_abs_no_incr

- **Variant**: `shift_abs_no_incr`
- **Location**: `EtnaLean/SystemF/Impl.lean:70` (inside `SystemF.Impl.shift`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 4))))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` — bespoke, seed 0, shrunk
  - `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 4))))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` — bespoke, seed 0, shrunk
- **Invariant violated**: shift x t must add one to exactly the term variables of t at or above the cutoff x (which grows by one under each Abs), so that subst can move a term under an Abs without capture, and pstep preserves the type of a closed well-typed term.
- **How the mutation triggers**: Under Abs, shift recurses with the same cutoff x instead of 1 + x, so the variable bound by the Abs is shifted as if it were free: an argument containing an Abs that uses its own variable, substituted under a binder, breaks.

### 4. shift_typ_tabs_no_incr

- **Variant**: `shift_typ_tabs_no_incr`
- **Location**: `EtnaLean/SystemF/Impl.lean:87` (inside `SystemF.Impl.shiftTyp`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 4))))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` — bespoke, seed 0, shrunk
  - `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 4))))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` — bespoke, seed 0, shrunk
- **Invariant violated**: shiftTyp x t must apply tshift x to every type annotation of t, the cutoff growing by one under each TAbs, so that subst can move a term under a TAbs without capture, and pstep preserves the type of a closed well-typed term.
- **How the mutation triggers**: Under TAbs, shiftTyp recurses with the same cutoff x instead of 1 + x, so the annotations inside a type abstraction shift its own bound type variable as if it were free: an argument containing a TAbs (e.g. the polymorphic identity) substituted under a TAbs changes type.

### 5. shift_var_all

- **Variant**: `shift_var_all`
- **Location**: `EtnaLean/SystemF/Impl.lean:58` (inside `SystemF.Impl.shift`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 4))))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` — bespoke, seed 0, shrunk
  - `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 4))))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` — bespoke, seed 0, shrunk
- **Invariant violated**: shift x t must add one to exactly the term variables of t at or above the cutoff x (which grows by one under each Abs), so that subst can move a term under an Abs without capture, and pstep preserves the type of a closed well-typed term.
- **How the mutation triggers**: The Var case ignores the cutoff and always returns Var (1 + y), so shift also renumbers variables bound inside the term: an argument with its own binders (e.g. the polymorphic identity) substituted under an Abs breaks.

### 6. shift_var_no_incr

- **Variant**: `shift_var_no_incr`
- **Location**: `EtnaLean/SystemF/Impl.lean:62` (inside `SystemF.Impl.shift`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 3)))))) (SystemF.Term.Var 0))))` — bespokeRecursive, seed 0, shrunk (bespoke and typeBased do not find it in 10^5 tests)
  - `((SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 3)))))) (SystemF.Term.Var 0))))` — bespokeRecursive, seed 0, shrunk (bespoke and typeBased do not find it in 10^5 tests)
- **Invariant violated**: shift x t must add one to exactly the term variables of t at or above the cutoff x (which grows by one under each Abs), so that subst can move a term under an Abs without capture, and pstep preserves the type of a closed well-typed term.
- **How the mutation triggers**: The Var case returns Var y unchanged, so shift is the identity: an open argument (a beta-redex under an Abs whose argument mentions the outer variable) substituted under another Abs is captured by it.

### 7. subst_abs_no_incr

- **Variant**: `subst_abs_no_incr`
- **Location**: `EtnaLean/SystemF/Impl.lean:151` (inside `SystemF.Impl.subst`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` — bespoke, seed 0, shrunk
  - `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` — bespoke, seed 0, shrunk
- **Invariant violated**: subst t x t' must replace variable x of t by t' (shifted past each binder it is moved under: shift 0 under Abs, shiftTyp 0 under TAbs), keep the variables below x and lower those above x by one, so that a beta step of pstep preserves the type of a closed well-typed term.
- **How the mutation triggers**: Under Abs, subst keeps looking for variable x instead of 1 + x, so in the body of a beta-redex it replaces the variable bound by an inner Abs instead of the redex's own variable.

### 8. subst_abs_no_shift

- **Variant**: `subst_abs_no_shift`
- **Location**: `EtnaLean/SystemF/Impl.lean:147` (inside `SystemF.Impl.subst`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 3)))))) (SystemF.Term.Var 0))))` — bespokeRecursive, seed 0, shrunk (bespoke and typeBased do not find it in 10^5 tests)
  - `((SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 3)))))) (SystemF.Term.Var 0))))` — bespokeRecursive, seed 0, shrunk (bespoke and typeBased do not find it in 10^5 tests)
- **Invariant violated**: subst t x t' must replace variable x of t by t' (shifted past each binder it is moved under: shift 0 under Abs, shiftTyp 0 under TAbs), keep the variables below x and lower those above x by one, so that a beta step of pstep preserves the type of a closed well-typed term.
- **How the mutation triggers**: Under Abs, t' is not shifted, so an open argument (a beta-redex under an Abs whose argument mentions the outer variable) substituted under another Abs is captured by it.

### 9. subst_tabs_no_shift

- **Variant**: `subst_tabs_no_shift`
- **Location**: `EtnaLean/SystemF/Impl.lean:160` (inside `SystemF.Impl.subst`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 1)))) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` — bespokeRecursive, seed 0, shrunk (bespoke and typeBased do not find it in 10^5 tests)
  - `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.App (SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)) (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 2) (SystemF.Typ.TVar 2))) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 1))))) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 1) (SystemF.Term.Var 0))))))` — bespokeRecursive, seed 0, shrunk (bespoke and typeBased do not find it in 10^5 tests)
- **Invariant violated**: subst t x t' must replace variable x of t by t' (shifted past each binder it is moved under: shift 0 under Abs, shiftTyp 0 under TAbs), keep the variables below x and lower those above x by one, so that a beta step of pstep preserves the type of a closed well-typed term.
- **How the mutation triggers**: Under TAbs, t' is not shifted by shiftTyp, so an argument whose annotations mention an outer type variable, substituted under a TAbs, has them captured by that TAbs.

### 10. subst_typ_tabs_no_incr

- **Variant**: `subst_typ_tabs_no_incr`
- **Location**: `EtnaLean/SystemF/Impl.lean:175` (inside `SystemF.Impl.substTyp`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))) (SystemF.Typ.Top)))` — bespoke, seed 0, shrunk
  - `((SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))) (SystemF.Typ.Top)))` — bespoke, seed 0, shrunk
- **Invariant violated**: substTyp t x ty must apply tsubst _ x ty to every type annotation of t, x growing by one and ty shifted by tshift 0 under each TAbs, so that a type beta step of pstep preserves the type of a closed well-typed term.
- **How the mutation triggers**: Under TAbs, substTyp keeps x instead of 1 + x, so a type beta step replaces the type variable bound by an inner TAbs instead of the outer one.

### 11. subst_typ_tabs_no_shift

- **Variant**: `subst_typ_tabs_no_shift`
- **Location**: `EtnaLean/SystemF/Impl.lean:179` (inside `SystemF.Impl.substTyp`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 1) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0))))) (SystemF.Typ.TVar 0))))` — bespokeRecursive, seed 0, shrunk (bespoke and typeBased do not find it in 10^5 tests)
  - `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 1) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0))))) (SystemF.Typ.TVar 0))))` — bespokeRecursive, seed 0, shrunk (bespoke and typeBased do not find it in 10^5 tests)
- **Invariant violated**: substTyp t x ty must apply tsubst _ x ty to every type annotation of t, x growing by one and ty shifted by tshift 0 under each TAbs, so that a type beta step of pstep preserves the type of a closed well-typed term.
- **How the mutation triggers**: Under TAbs, ty is not shifted, so an open type argument (one mentioning an outer type variable) substituted under a TAbs is captured by it.

### 12. subst_var_flip

- **Variant**: `subst_var_flip`
- **Location**: `EtnaLean/SystemF/Impl.lean:133` (inside `SystemF.Impl.subst`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.TVar 0)) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 1))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` — bespoke, seed 0, shrunk
  - `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.TVar 0)) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 1))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` — bespoke, seed 0, shrunk
- **Invariant violated**: subst t x t' must replace variable x of t by t' (shifted past each binder it is moved under: shift 0 under Abs, shiftTyp 0 under TAbs), keep the variables below x and lower those above x by one, so that a beta step of pstep preserves the type of a closed well-typed term.
- **How the mutation triggers**: The Var case lowers the variables below x and keeps those above x, the reverse of the correct code: in the body of a beta-redex the variables bound inside the body are renumbered.

### 13. subst_var_no_decr

- **Variant**: `subst_var_no_decr`
- **Location**: `EtnaLean/SystemF/Impl.lean:138` (inside `SystemF.Impl.subst`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)) (SystemF.Term.Var 1)) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0))))))` — bespokeRecursive, seed 0, shrunk (bespoke and typeBased do not find it in 10^5 tests)
  - `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 2))) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0))))))` — bespokeRecursive, seed 0, shrunk (bespoke and typeBased do not find it in 10^5 tests)
- **Invariant violated**: subst t x t' must replace variable x of t by t' (shifted past each binder it is moved under: shift 0 under Abs, shiftTyp 0 under TAbs), keep the variables below x and lower those above x by one, so that a beta step of pstep preserves the type of a closed well-typed term.
- **How the mutation triggers**: Variables above x are not lowered, so after a beta step under a binder the body's references to outer variables point one binder too far (or out of scope).

### 14. tshift_all_no_incr

- **Variant**: `tshift_all_no_incr`
- **Location**: `EtnaLean/SystemF/Impl.lean:47` (inside `SystemF.Impl.tshift`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 4))))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` — bespoke, seed 0, shrunk
  - `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 4))))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))))` — bespoke, seed 0, shrunk
- **Invariant violated**: tshift x ty must add one to exactly the type variables of ty at or above the cutoff x (which grows by one under each All), so that a type moved under one more type binder (getVar through an EBound; tsubst and substTyp under All / TAbs) still refers to the same binders, and pstep preserves the type of a closed well-typed term.
- **How the mutation triggers**: Under All, tshift recurses with the same cutoff x instead of 1 + x, so the All's own bound type variable is shifted as if it were free: shifting a polymorphic type (getVar under a TAbs) breaks it.

### 15. tshift_tvar_all

- **Variant**: `tshift_tvar_all`
- **Location**: `EtnaLean/SystemF/Impl.lean:34` (inside `SystemF.Impl.tshift`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Var 2))))) (SystemF.Term.TApp (SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))) (SystemF.Typ.Top))))` — bespoke, seed 0, shrunk
  - `((SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.All (SystemF.Typ.Top) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Var 2))))) (SystemF.Term.TApp (SystemF.Term.App (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0))))) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 0)))) (SystemF.Typ.Top))))` — bespoke, seed 0, shrunk
- **Invariant violated**: tshift x ty must add one to exactly the type variables of ty at or above the cutoff x (which grows by one under each All), so that a type moved under one more type binder (getVar through an EBound; tsubst and substTyp under All / TAbs) still refers to the same binders, and pstep preserves the type of a closed well-typed term.
- **How the mutation triggers**: The TVar case ignores the cutoff and always returns TVar (1 + y), so tshift also renumbers the type variables bound inside the type: a variable of polymorphic type (e.g. All Top (Arr (TVar 0) (TVar 0))) looked up under a type binder, or a polymorphic type substituted under an All, gets a different type.

### 16. tshift_tvar_no_incr

- **Variant**: `tshift_tvar_no_incr`
- **Location**: `EtnaLean/SystemF/Impl.lean:38` (inside `SystemF.Impl.tshift`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 1))))) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)))))` — bespokeRecursive, seed 0, shrunk (bespoke and typeBased do not find it in 10^5 tests)
  - `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.Var 1))))) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)))))` — bespokeRecursive, seed 0, shrunk (bespoke and typeBased do not find it in 10^5 tests)
- **Invariant violated**: tshift x ty must add one to exactly the type variables of ty at or above the cutoff x (which grows by one under each All), so that a type moved under one more type binder (getVar through an EBound; tsubst and substTyp under All / TAbs) still refers to the same binders, and pstep preserves the type of a closed well-typed term.
- **How the mutation triggers**: The TVar case returns TVar y unchanged, so tshift is the identity: getVar no longer shifts a term variable's type past the type binders bound after it, so a variable whose type mentions an outer type variable, used under a TAbs, gets a type that names the inner binder; a type beta step then exposes the mismatch.

### 17. tsubst_all_no_tshift

- **Variant**: `tsubst_all_no_tshift`
- **Location**: `EtnaLean/SystemF/Impl.lean:121` (inside `SystemF.Impl.tsubst`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 3) (SystemF.Term.Var 0)))))) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)))))` — bespokeRecursive, seed 0, shrunk (bespoke and typeBased do not find it in 10^5 tests)
  - `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 3) (SystemF.Term.Var 0)))))) (SystemF.Typ.Arr (SystemF.Typ.TVar 0) (SystemF.Typ.TVar 0)))))` — bespokeRecursive, seed 0, shrunk (bespoke and typeBased do not find it in 10^5 tests)
- **Invariant violated**: tsubst ty x ty' must replace type variable x of ty by ty' (shifted by tshift 0 under each All), keep the type variables below x and lower those above x by one (their binder is gone), so that a type beta step and getTyp's TApp case give the right type, and pstep preserves the type of a closed well-typed term.
- **How the mutation triggers**: Under All, ty' is not shifted, so an open type argument (one mentioning an outer type variable) substituted under a quantifier is captured by it: a type application with an open type argument, under a TAbs, of a type abstraction whose type has a nested All gets the wrong type.

### 18. tsubst_tvar_flip

- **Variant**: `tsubst_tvar_flip`
- **Location**: `EtnaLean/SystemF/Impl.lean:101` (inside `SystemF.Impl.tsubst`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Var 1)))))) (SystemF.Typ.Top)))` — bespoke, seed 0, shrunk
  - `((SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Var 1)))))) (SystemF.Typ.Top)))` — bespoke, seed 0, shrunk
- **Invariant violated**: tsubst ty x ty' must replace type variable x of ty by ty' (shifted by tshift 0 under each All), keep the type variables below x and lower those above x by one (their binder is gone), so that a type beta step and getTyp's TApp case give the right type, and pstep preserves the type of a closed well-typed term.
- **How the mutation triggers**: The TVar case lowers the type variables below x and keeps those above x, the reverse of the correct code: instantiating a type abstraction whose body mentions a type variable bound inside the body renumbers it.

### 19. tsubst_tvar_no_shift

- **Variant**: `tsubst_tvar_no_shift`
- **Location**: `EtnaLean/SystemF/Impl.lean:106` (inside `SystemF.Impl.tsubst`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TApp (SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 1) (SystemF.Term.Var 0)))) (SystemF.Typ.TVar 0)) (SystemF.Typ.TVar 0))))` — bespokeRecursive, seed 0, shrunk (bespoke and typeBased do not find it in 10^5 tests)
  - `((SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TApp (SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.TVar 0) (SystemF.Term.Abs (SystemF.Typ.TVar 1) (SystemF.Term.Var 0)))) (SystemF.Typ.TVar 0)) (SystemF.Typ.TVar 0))))` — bespokeRecursive, seed 0, shrunk (bespoke and typeBased do not find it in 10^5 tests)
- **Invariant violated**: tsubst ty x ty' must replace type variable x of ty by ty' (shifted by tshift 0 under each All), keep the type variables below x and lower those above x by one (their binder is gone), so that a type beta step and getTyp's TApp case give the right type, and pstep preserves the type of a closed well-typed term.
- **How the mutation triggers**: Type variables above x are not lowered, so after a type beta step under a type binder the body's references to outer type variables point one binder too far (or out of scope).

### 20. tsubst_tvar_over_shift

- **Variant**: `tsubst_tvar_over_shift`
- **Location**: `EtnaLean/SystemF/Impl.lean:111` (inside `SystemF.Impl.tsubst`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Var 1)))))) (SystemF.Typ.Top)))` — bespoke, seed 0, shrunk
  - `((SystemF.Term.TApp (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.TVar 0) (SystemF.Term.TAbs (SystemF.Typ.Top) (SystemF.Term.Abs (SystemF.Typ.Top) (SystemF.Term.Var 1)))))) (SystemF.Typ.Top)))` — bespoke, seed 0, shrunk
- **Invariant violated**: tsubst ty x ty' must replace type variable x of ty by ty' (shifted by tshift 0 under each All), keep the type variables below x and lower those above x by one (their binder is gone), so that a type beta step and getTyp's TApp case give the right type, and pstep preserves the type of a closed well-typed term.
- **How the mutation triggers**: Type variables below x are lowered as well as those above it: instantiating a type abstraction whose body mentions a type variable bound inside the body renumbers it.
