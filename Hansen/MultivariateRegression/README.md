# Hansen Chapter 11: Multivariate Regression, in Lean

This is the `Hansen/MultivariateRegression` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 11 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), cited by the
manuscript's printed pages (pp. 307–331). Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 11 treats systems of regression equations: systems least squares and its finite-sample
moments, joint asymptotic normality across equations (Theorems 11.1–11.3), seemingly unrelated
regression and its efficiency (Theorems 11.4–11.6), Gaussian maximum likelihood as iterated SUR,
reduced rank regression (Theorem 11.7), principal components (Definition 11.1, Theorem 11.8),
factor models, least-squares factor estimation (Theorem 11.9) with its large-`k` justification
(Assumption 11.1), factor-augmented regression, and the Wishart distribution with Hotelling's
`T²` (Definition 11.2, Theorems 11.10–11.12). Following the programme's decision 4, the
asymptotic theorems are corollaries of Hayashi's multiple-equation GMM (Chapter 4), whose
ergodic stationary setting covers Hansen's i.i.d. sampling, with Hayashi's i.i.d. normal designs
showing the hypotheses satisfiable; Theorem 11.10 is the Foundations F3 result. New here are the
systems algebra, SUR = OLS, the efficiency inequality, the MLE fixed point, reduced rank
regression through F1's generalised eigenvalue extrema, PCA, factor models, and **Theorems 11.11
and 11.12 for every dimension `m`** (F3 had `m = 1`): the conditional chi-square step, the almost
sure full rank of a Gaussian matrix (by induction on the columns), a Schur-complement identity and
a Householder reduction. Ten printed errors are recorded in [corrections](docs/corrections.md),
with Lean counterexamples to the scaling of Theorem 11.12, the constant of the reduced-rank
likelihood and the `σⱼ^{-1/2}` of §11.8. The library contains **143 theorems**.

* **Systems least squares** (§§11.2–11.4): `X̄ᵢ`, stacking, (11.4) = equation-by-equation OLS
  (`eq_11_4`), common regressors and (11.6) (`sys_common_kron`, `eq_11_6`), unbiasedness and the
  conditional variances (`sys_unbiased`, `sys_var`, `sys_var_homo`, `sys_var_common`,
  `sys_var_common_homo`).
* **Asymptotics** (§§11.5–11.7): `theorem_11_1`, `theorem_11_2`, `theorem_11_3`,
  `theorem_11_4`, `theorem_11_6`, with the designs `msys_ols_instance`, `msys_sur_instance`.
* **SUR** (§§11.7–11.8): (11.16)–(11.17) (`eq_11_16`, `eq_11_17`), SUR = OLS for common regressors
  and for a diagonal `Σ` (`sur_eq_ols_common`, `sur_eq_ols_diag`), and Theorem 11.5
  (`theorem_11_5`, through the matrix Cauchy–Schwarz inequality `sur_hint_ineq`).
* **Maximum likelihood** (§11.9): the likelihood in trace form, the exact `β`- and `S`-steps and
  the MLE as the iterated-SUR fixed point (`mle_eq_iterated_sur`), equal to OLS with common
  regressors (`mle_common`).
* **Reduced rank regression** (§11.11): the Theorem A.1.8 step of (11.20) (`eq_11_20_det`) and
  Theorem 11.7 (`theorem_11_7_min`, `theorem_11_7_argmin`, `theorem_11_7_loglik`).
* **Principal components** (§11.12): `IsPCWeight`, `theorem_11_8`, `pca_var_U`, `pca_shares`.
* **Factor models** (§§11.13–11.16): (11.24), rotations, Bartlett and regression scoring with the
  MSE comparison (`factor_mse_compare`), Theorem 11.9 (`theorem_11_9_lower`, `theorem_11_9`),
  `Assumption111` with an instance and `var[F̂] → 0` (`afm_var_tendsto`), and (11.26)
  (`eq_11_26`).
* **Wishart and Hotelling** (§11.17): `def_11_2`, `theorem_11_10`, `theorem_11_11`,
  `theorem_11_11_book`, `theorem_11_12`.
* **Exercises** (§11.18): `exercise_11_1`–`exercise_11_6`, `exercise_11_14_*`,
  `exercise_11_15_*`; the others are the theorems above.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| `HANMultivariateRegression/Systems.lean` | 22 | §§11.2–11.4: stacking, (11.4)–(11.6), conditional moments |
| `HANMultivariateRegression/Wishart.lean` | 31 | §11.17: Definition 11.2, Theorems 11.10–11.12 |
| `HANMultivariateRegression/SUR.lean` | 15 | §§11.7–11.8: (11.16)–(11.17), SUR = OLS, Theorem 11.5 |
| `HANMultivariateRegression/MLE.lean` | 9 | §11.9: Gaussian MLE = iterated SUR |
| `HANMultivariateRegression/ReducedRank.lean` | 11 | §11.11: (11.20), Theorem 11.7 |
| `HANMultivariateRegression/PCA.lean` | 5 | §11.12: Definition 11.1, Theorem 11.8 |
| `HANMultivariateRegression/Factors.lean` | 12 | §11.13: (11.24), factor scores |
| `HANMultivariateRegression/ApproxFactors.lean` | 14 | §§11.14–11.16: Theorem 11.9, Assumption 11.1, (11.26) |
| `HANMultivariateRegression/Asymptotics.lean` | 11 | §§11.5–11.7: Theorems 11.1–11.4, 11.6 |
| `HANMultivariateRegression/Exercises.lean` | 13 | Exercises 11.1–11.3, 11.5–11.6, 11.14–11.15 |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```
