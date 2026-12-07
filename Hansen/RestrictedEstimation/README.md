# Hansen Chapter 8: Restricted Estimation, in Lean

This is the `Hansen/RestrictedEstimation` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 8 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), cited by the
manuscript's printed pages (pp. 196–220). Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 8 estimates a linear projection under restrictions `R'β = c`: constrained least squares
(CLS) and its exact finite-sample theory in the homoskedastic and normal regression models
(Theorems 8.1–8.5, the Hausman equality (8.18)), minimum distance (MD) estimation and its
asymptotic theory (Theorems 8.6–8.8), the efficient MD estimator and the matrix inequalities
(8.27)–(8.28) (Theorem 8.9), the exclusion-restriction example in which CLS is less efficient than
OLS ((8.29)–(8.34)), the asymptotic Hausman equality (8.37), misspecified and locally misspecified
constraints ((8.38)–(8.43)), nonlinear constraints (Theorem 8.10) and a single inequality
constraint (§8.15). CLS is Hayashi Chapter 1's restricted least squares for the transposed
restriction matrix, so (8.3)–(8.8) are corollaries of it; the asymptotics run on Hansen
Chapter 7's random sample and the Foundations F1, F3, F4 and F6. The consistency of the
constrained estimator, which the book assumes in the proof of Theorem 8.10, is proved for any
constraint set. A Gaussian design with an exclusion restriction and Chapter 7's heteroskedastic
design show that all hypothesis bundles are satisfiable. Ten printed errors are recorded in
[corrections](docs/corrections.md), among them the `(2,2)` block of the §8.16 proof of (8.28)
(`W` for `W⁻¹`) and the sign of the local-alternative bias in (8.43), both with Lean
counterexamples. The library contains **132 theorems**.

* **Constrained least squares** (§§8.1–8.3): (8.3)–(8.9) (`clsCoef`, `eq_8_3`, `eq_8_6_8_7`,
  `eq_8_8`, `eq_8_9`), the exclusion restriction (8.13) (`eq_8_13`), Exercises 8.1–8.5 and
  8.22(a) by reparametrisation (`cls_substitution`).
* **Finite-sample theory** (§8.4): Theorems 8.1–8.5 (`theorem_8_1` … `theorem_8_5`), (8.17),
  (8.18) (`eq_8_17`, `eq_8_18`), independence under normality (`cls_indep_diff`), the degenerate
  coordinate of an excluded regressor (`cls_vzero_excluded`).
* **Minimum distance algebra** (§§8.5, 8.8–8.9, 8.11, 8.16): (8.21)–(8.24) (`eq_8_21`,
  `eq_8_22`, `eq_8_23`, `eq_8_24`), Exercises 8.10, 8.14 and (8.27)–(8.28) (`eq_8_27`,
  `eq_8_28`, `md_diff_eq`, `md_sandwich`), the §8.16 blocks (`sec_8_16_blocks`,
  `sec_8_16_printed_false`), (8.30)–(8.34) (`eq_8_30`, `eq_8_31`, `eq_8_32_8_34`), Exercise
  8.18(a).
* **Asymptotics** (§§8.6–8.8, 8.10–8.11, 8.13, 8.15): Assumptions 8.1–8.2, Theorems 8.6–8.9
  (`theorem_8_6` … `theorem_8_9`), (8.25), (8.35), (8.37) (`eq_8_25`, `eq_8_35`, `eq_8_37`),
  misspecification (8.38), (8.40) (`eq_8_38`, `eq_8_40`), local alternatives (8.43) with the
  corrected sign (`eq_8_43`, `eq_8_43_printed_false`), the half-normal limit
  (`sec_8_15_half_normal`).
* **Nonlinear and inequality constraints** (§§8.14–8.16): consistency over any constraint set
  (`nl_consistent`), Assumption 8.3, Theorem 8.10 (`theorem_8_10`, `theorem_8_10_ols`), the single
  non-negativity constraint (`sec_8_15_boundary`).
* **Instances** (non-vacuity): `inst_gaussian_model`, `inst_asymptotic`, `inst_theorem_8_10`.
* **Exercises** (§8.17): Exercises 8.18(b), 8.20(b), (c), (e), (f), 8.21(a), 8.22(b); the others
  are proved with the results they ask for (see the [source map](docs/source-map.md)).
* **Independent samples** (Exercise 8.18(b)): the stacked normality of the two OLS estimators
  is derived from the independence of the samples (`indsamp_indepFun_olsB`,
  `exercise_8_18_b_indep`, `exercise_8_18_b_ols`).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| `HANRestrictedEstimation/CLS.lean` | 25 | §§8.1–8.3: CLS, (8.3)–(8.13), Exercises 8.1–8.5, 8.22(a) |
| `HANRestrictedEstimation/FiniteSample.lean` | 18 | §8.4: Theorems 8.1–8.5, (8.16)–(8.18) |
| `HANRestrictedEstimation/MinimumDistance.lean` | 33 | §§8.5, 8.8–8.9, 8.11, 8.13, 8.16: (8.19)–(8.34), (8.37)–(8.38) algebra, Exercises 8.4(b), 8.10, 8.14–8.18(a) |
| `HANRestrictedEstimation/Asymptotics.lean` | 28 | §§8.6–8.8, 8.10–8.11, 8.13, 8.15: Theorems 8.6–8.9, (8.25), (8.35), (8.37)–(8.43) |
| `HANRestrictedEstimation/Nonlinear.lean` | 9 | §§8.14–8.16: consistency, Assumption 8.3, Theorem 8.10, §8.15 |
| `HANRestrictedEstimation/Instances.lean` | 9 | Gaussian and heteroskedastic designs (non-vacuity) |
| `HANRestrictedEstimation/Exercises.lean` | 7 | Exercises 8.18(b), 8.20, 8.21(a), 8.22(b) |
| `HANRestrictedEstimation/IndependentSamples.lean` | 3 | Exercise 8.18(b) from the independence of the two samples (OLS on independent samples; F4 `indjoint_stack_gaussian`) |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```

`scripts/verify.py` builds the library, elaborates all sources freshly in one file, and audits that
every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.
