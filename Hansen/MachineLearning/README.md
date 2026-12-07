# Hansen Chapter 29: Machine Learning, in Lean

This is the `Hansen/MachineLearning` proof project in LeanEconometrics. It covers Chapter 29 of
Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), cited by the manuscript's
printed pages (922–957). Run the commands below from this directory.

The chapter studies ridge regression, the Lasso and its oracle inequality, elastic net and
post-Lasso, regression trees, bagging and random forests, and inference after machine-learning
first steps (Lasso IV, double selection, post-regularisation, DML). The ridge moments use
Hayashi's Chapter 1 moment algebra and Hansen's Chapter 4, the leave-one-out formula F1's
Sherman–Morrison identity and Hansen's Chapter 3, the Mallows criterion Hansen's Chapter 28, the
Lasso rates F2's Hölder and Boole inequalities and Mathlib's sub-Gaussian bounds. Nine printed
errors are recorded, with Lean counterexamples to Theorem 29.2 (ridge vs OLS under
heteroskedasticity), the printed leave-one-out estimator, the exponent in (29.30), the
normaliser in (29.20) and DML1; the high-dimensional asymptotics of Theorems 29.4–29.6 are
deferred (proposal decision 6). See [corrections](docs/corrections.md) and the
[source map](docs/source-map.md). The library contains **141 theorems**.

* **Norms** (§§29.3–29.4): (29.1)–(29.4), additivity, monotonicity (`eq_29_1`–`eq_29_4`,
  `norms_monotone`, `norms_pnorm_additive`).
* **Ridge** (§§29.5–29.6): penalised and dual forms (`eq_29_5`, `ridge_isMin`,
  `ridge_constrained`), group penalties, Theorem 29.1 (`theorem_29_1`), (29.7) (`eq_29_7`),
  (29.8)–(29.9) (`eq_29_8`, `eq_29_9`), (29.28) exactly (`eq_29_28`), Theorem 29.2 under
  homoskedasticity (`theorem_29_2`) and its heteroskedastic counterexample
  (`theorem_29_2_printed_false`).
* **Lasso** (§§29.8, 29.13–29.14): existence, convexity, KKT characterisation
  (`lasso_isLasso_iff_kkt`), uniqueness (`lasso_fitted_unique`, `lasso_unique_of_posDef`),
  soft thresholding (`lasso_orthonormal`), post-Lasso as hard thresholding
  (`lasso_postLasso_orthonormal`), non-invariance, elastic net (`enet_unique`).
* **Oracle inequality** (§29.11): (29.32)–(29.34) (`eq_29_32`, `rates_cone`, `rates_bounds`),
  the maximal inequality (`eq_29_30`), **Theorem 29.3** (`theorem_29_3`, `theorem_29_3_det`)
  with a non-vacuity instance; §29.12 example (`rates_approx_constant`).
* **Trees and bagging** (§§29.15–29.17): branch means (`tree_split_min`), out-of-bag
  `(1 − 1/n)ⁿ → e⁻¹` (`bag_oob_tendsto`), variance of correlated bootstrap averages
  (`forest_var_mean`), and the bagging example `E[θ̂_pms] = θ(1 − F₃(c, θ²))` via Bock's
  identity (`bag_mean_pms`, `bag_bagging`).
* **Inference** (§§29.19–29.22): 2SLS = OLS for wide instruments, (29.20) corrected
  (`eq_29_20`), reduced form and `E[U | X] = 0`, Neyman orthogonality
  (`inf_neyman_orthogonal`), (29.41) (`eq_29_41`), DML1/DML2 (`inf_dml1_printed_false`),
  (29.27) (`eq_29_27_moments`).
* **Exercises** 29.1–29.8.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| `Norms` | 16 | §§29.3–29.4: `p`-norms, (29.1)–(29.4), `X'X` singular for `p > n` |
| `Ridge` | 23 | §29.5: ridge, (29.5), dual, groups, Theorem 29.1, (29.7), scaling |
| `RidgeMSE` | 14 | §29.6: (29.8)–(29.10), (29.28), Theorem 29.2 and its counterexample |
| `Lasso` | 26 | §§29.8, 29.13–29.14: KKT, existence, uniqueness, thresholds, elastic net, post-Lasso |
| `LassoRates` | 21 | §§29.11–29.12: REC, (29.29)–(29.34), Theorem 29.3, approximate sparsity |
| `Inference` | 19 | §§29.19–29.22: Lasso IV, (29.20), (29.24)–(29.25), orthogonality, (29.41), DML |
| `TreesBagging` | 7 | §§29.15–29.17: sample splits, out-of-bag, forest variance |
| `BaggingBock` | 3 | §29.16: the bagging example, `E[θ̂_pms] = θ(1 − F₃(c, θ²))`, bagging estimator |
| `Exercises` | 12 | Exercises 29.1–29.8 |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```

`verify.py` builds the library, elaborates all sources afresh and audits every declaration's
axioms (only `propext`, `Classical.choice` and `Quot.sound` are allowed).
