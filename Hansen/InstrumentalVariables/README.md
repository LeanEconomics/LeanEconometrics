# Hansen Chapter 12: Instrumental Variables, in Lean

This is the `Hansen/InstrumentalVariables` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 12 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), cited by the
manuscript's printed pages (pp. 332–413). Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 12 treats endogeneity and instrumental variables: the endogeneity examples, instruments
(Definition 12.1), the reduced form and identification, the IV, Wald, 2SLS and LIML estimators,
the asymptotic theory of 2SLS (Theorems 12.1–12.6), generated regressors, control functions,
endogeneity and overidentification tests, local average treatment effects, identification failure
and weak instruments. Following the programme's decision 4, the asymptotic theorems are
corollaries of Hayashi's single-equation GMM results (Chapter 3), whose ergodic stationary
setting covers Hansen's i.i.d. sampling, with Gaussian over- and just-identified designs (an endogenous
regressor) showing Assumptions 12.1–12.2 satisfiable; the exact tests are
corollaries of Hansen Chapter 5 and the weak-instrument limit of Hayashi's Analytical Exercise 10.
New here are the IV/2SLS algebra (the demeaned and Wald forms, the FWL and projection-split
representations (12.32), clustering), **LIML as the `k`-class estimator with the smallest
variance ratio `κ̂`** (the first-order condition (12.38) and (12.37), which Hayashi's Chapter 8
cites to Davidson–MacKinnon), the variance comparisons of §12.17, the generated-regressor algebra
and Theorem 12.11, the control function = 2SLS identity, the Durbin–Wu–Hausman algebra
(`T = W⁰`), the LATE theorem (12.68) under Assumption 12.3 with an instance, and the
identification-failure limit `β̂_iv − β →d ξ₁/ξ₂`. Seven printed errors are recorded in
[corrections](docs/corrections.md), with Lean counterexamples to two steps of the LATE proof;
Kinal's theorem (12.7) and the many-instrument theory (12.19) are deferred (proposal decision 6).
The library contains **135 theorems**.

* **Endogeneity** (§§12.2–12.4): `β* = β + E[XX']⁻¹E[Xe]` (`eq_12_2`), measurement error
  (`endo_measurement_error`), supply and demand (`endo_supply_demand`, `endo_figure_12_1b`).
* **Instruments and identification** (§§12.5–12.8): `IsInstrument` with `ident_instance_over`,
  the reduced form (`eq_12_16`, `ident_gammaBar_eq`, `ident_lambda_eq`), (12.22)–(12.23)
  (`eq_12_22`, `ident_rank_eq`, `ident_rank_gammaBar_iff`), explicit solutions.
* **IV and 2SLS algebra** (§§12.9–12.12, 12.25): `ivData`, `eq_12_24`–`eq_12_26`, `eq_12_28`,
  `tslsData`, `eq_12_29`, `est_tsls_just`, `est_fitted_eq`, `est_tsls_fwl`,
  `est_projMat_split`, `eq_12_32`, `est_fitted_resid`, `est_cluster`.
* **LIML** (§12.13): `liml_kappa_ge_one`, `liml_attained`, `liml_kernel`, `eq_12_38`, `eq_12_37`,
  `liml_eq_kclass`, `liml_iv_form`, `liml_mu_form`, `liml_mu`.
* **Asymptotics** (§§12.15–12.21): `Assumption121`, `Assumption122`, `theorem_12_1`–`theorem_12_6`,
  `asy_homoskedastic`, with the instances `inst_assumption122_over`, `inst_assumption122_just`; §12.17 (`var_rotation`,
  `var_more_instruments`) and (12.41) (`eq_12_41`).
* **Generated regressors** (§12.26): `eq_12_50`, `gen_beta2_zero`, `gen_ls`, `gen_vhat_eq`,
  `gen_vbeta_eq`, `theorem_12_10`, `theorem_12_11`.
* **Tests** (§§12.28–12.32): control function = 2SLS (`eq_12_61`), Durbin–Wu–Hausman
  (`tests_dwh_contrast`, `dwh_delta`, `dwh_qstar`, `dwh_T_eq`), `theorem_12_15`,
  `theorem_12_16`, `theorem_12_17` (`C*`), `tests_basmann`, `tests_rotation`.
* **LATE** (§12.34): `eq_12_27`, `Assumption123`, `eq_12_68`, `late_instance`, the printed
  steps refuted (`late_identity_printed_false`, `late_step_printed_false`).
* **Weak instruments** (§§12.35–12.38): `eq_12_35_iv`, `failure_not_consistent`,
  `theorem_12_18_iv`, `eq_12_83`, `eq_12_84_event`.
* **Exercises** (§12.43): `exercise_12_1`–`exercise_12_5`, `exercise_12_7_b`, `exercise_12_8`,
  `exercise_12_9`, `exercise_12_10_a`, `exercise_12_11_c`, `exercise_12_13`, `exercise_12_14_a`,
  `exercise_12_15_a`, `exercise_12_15_d`, `exercise_12_16_a`, `exercise_12_16_f`,
  `exercise_12_20`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| `HANInstrumentalVariables/Endogeneity.lean` | 6 | §§12.2–12.4: projection vs structural coefficients, examples |
| `HANInstrumentalVariables/Identification.lean` | 12 | §§12.5–12.8: Definition 12.1, reduced form, identification |
| `HANInstrumentalVariables/Estimators.lean` | 17 | §§12.9–12.12, 12.25: IV, Wald, 2SLS representations, clustering |
| `HANInstrumentalVariables/LIML.lean` | 15 | §12.13: LIML, the `k`-class identity, (12.37)–(12.38) |
| `HANInstrumentalVariables/Asymptotics.lean` | 17 | §§12.15–12.21: Assumptions 12.1–12.2, Theorems 12.1–12.6 |
| `HANInstrumentalVariables/Instance.lean` | 9 | Gaussian designs (over- and just identified) satisfying Assumption 12.2 |
| `HANInstrumentalVariables/Variance.lean` | 3 | §§12.17–12.18: variance comparisons, (12.41) |
| `HANInstrumentalVariables/Generated.lean` | 6 | §12.26: (12.50)–(12.57), Theorem 12.11 |
| `HANInstrumentalVariables/Exact.lean` | 2 | Theorems 12.10 and 12.15 |
| `HANInstrumentalVariables/Tests.lean` | 8 | §§12.28–12.32: control function, DWH contrast, Theorems 12.16–12.17 |
| `HANInstrumentalVariables/DWH.lean` | 5 | §12.29: the Durbin–Wu–Hausman algebra (12.64) |
| `HANInstrumentalVariables/LATE.lean` | 11 | §12.34 and (12.27): Assumption 12.3, (12.68), corrections |
| `HANInstrumentalVariables/WeakIV.lean` | 7 | §§12.35–12.38: identification failure, Theorem 12.18 (IV), (12.83)–(12.84) |
| `HANInstrumentalVariables/Exercises.lean` | 17 | Exercises 12.1–12.21 (analytic parts) |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```
