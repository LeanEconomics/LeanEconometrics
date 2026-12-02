# Hansen Chapter 5: Normal Regression, in Lean

This is the `Hansen/NormalRegression` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 5 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), cited by the
manuscript's printed pages (pp. 138–155). Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 5 gives the exact finite-sample theory of the normal regression model. Most of the
distribution theory is shared: the chi-squared, Student `t` and `F` laws, Gaussian quadratic forms,
Cochran's theorem and Gaussian conditioning are proved once in F3 (`EMFSamplingDistributions`),
and the normal-theory results for least squares and the likelihood are Hayashi's Chapter 1
(`HAYFiniteSampleOLS`); Hansen's statements are given here as corollaries where their form
differs. New here are the moments of the standard normal (Theorem 5.1), joint normality as a
homoskedastic linear conditional mean model (§5.4), the likelihood as a product of normal
densities, the exact coverage of the confidence intervals for a coefficient and for the error
variance, the t test and its p-value, the `F` test derived as Hansen does from the idempotent
`M₁ − M` and Cochran's theorem, the equivalence of the likelihood ratio and `F` tests, and the
exercises. As in Hayashi's Chapter 1, "conditional on `X`" is a fixed regressor matrix of full
column rank with errors `e ~ N(0, Iₙσ²)`. Four printed errors are recorded in
[corrections](docs/corrections.md), with Lean counterexamples to the information matrix (5.20)
and to Exercise 5.9 for weakly increasing transformations. Theorem 5.10 (a numerical `t`-quantile
bound) is not formalised and Kinal's Theorem 5.5 is deferred (proposal decision 6). The project
depends on F1 (`EMFMatrixAlgebra`), F3 (`EMFSamplingDistributions`), Hayashi Chapter 1
(`HAYFiniteSampleOLS`) and Hansen Chapters 3–4 (`HANLeastSquaresAlgebra`,
`HANLeastSquaresRegression`). The library contains **66 theorems**.

* **The normal distribution** (§§5.2–5.4): Theorem 5.1 (`theorem_5_1_1` … `theorem_5_1_4`,
  `theorem_5_1`), Theorem 5.2 (`theorem_5_2`), Theorem 5.3 (`theorem_5_3_2`, `theorem_5_3_4`,
  `theorem_5_3_5`; the other parts are F3's theorems), joint normality and linear regression
  (`nd_sec_5_4`, `nd_sec_5_4_instance`).
* **Likelihood** (§5.5): the density product and (5.2) (`lik_density_product`, `eq_5_2`), the MLE
  (5.3)–(5.6) (`eq_5_3`, `eq_5_4_5_5`, `eq_5_6`), existence of the MLE (`lik_unbounded_of_resid_zero`,
  `lik_resid_pos_ae`).
* **Exact distributions and intervals** (§§5.6–5.12): the model instance (`nr_instance`),
  Theorems 5.4, 5.6–5.9, 5.11–5.12 (`theorem_5_4`, `eq_5_7`, `theorem_5_6`, `theorem_5_7`,
  `tStat`, `theorem_5_8`, `eq_5_9`, `theorem_5_9`, `theorem_5_11`, `theorem_5_12`), the p-value
  rule (`dist_pvalue_lt_iff`).
* **Likelihood ratio and F tests** (§5.13): `M₁ − M` (`lr_annDiff`), (5.18)–(5.19) (`lrStat`,
  `fStat`, `eq_5_18`), Theorem 5.13 (`theorem_5_13`, `lr_fDist_critical`, `lr_pvalue_lt_iff`).
* **Information bound** (§5.14): the scores (`ib_scores`), (5.20) corrected (`eq_5_20`,
  `eq_5_20_printed_false`).
* **Exercises** (§5.15): all twelve (`exercise_5_1` … `exercise_5_12`, with
  `exercise_5_9_printed_false`, `exercise_5_9_sigma`).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| `HANNormalRegression/NormalDistribution.lean` | 13 | Theorems 5.1–5.3, §5.4 |
| `HANNormalRegression/Likelihood.lean` | 9 | §5.5: likelihood, (5.2)–(5.6), existence of the MLE |
| `HANNormalRegression/Distributions.lean` | 17 | §§5.6–5.12: Theorems 5.4, 5.6–5.9, 5.11–5.12, intervals, p-values |
| `HANNormalRegression/LikelihoodRatio.lean` | 9 | §5.13: (5.18)–(5.19), `M₁ − M`, Theorem 5.13 |
| `HANNormalRegression/InformationBound.lean` | 4 | §5.14: scores, (5.20) corrected |
| `HANNormalRegression/Exercises.lean` | 14 | Exercises 5.1–5.12 |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```

`scripts/verify.py` builds the library, elaborates all sources freshly in one file, and audits that
every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.
