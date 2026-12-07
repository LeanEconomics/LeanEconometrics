# Hansen Chapter 4: Least Squares Regression, in Lean

This is the `Hansen/LeastSquaresRegression` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 4 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), cited by the
manuscript's printed pages (pp. 98–137). Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 4 derives the finite-sample moments of least squares conditional on the regressors. As in
Hayashi's Chapter 1 project, "conditional on `X`" is formalised for a fixed regressor matrix of
full column rank and a random error with `E[e] = 0` and `var[e] = D`; Hayashi's results give the
homoskedastic and GLS cases, and this project adds Hansen's heteroskedastic forms (sandwich
covariances, sums over observations), residual and prediction-error moments, the variance
estimators `σ̂²`, `s²`, `σ̄²`, the mean-square forecast error (Theorem 4.6), the classical and
HC0–HC3 covariance estimators and their biases, standard errors, sparse dummies, `R̄²` and `R̃²`,
multicollinearity, and clustered sampling (Theorem 4.7, the Moulton factor, Arellano's
estimator, the cluster leave-one-out formulas). The centrepiece is Hansen's Gauss–Markov and
Aitken Theorems 4.4–4.5 without the linearity restriction: their printed proof (§4.24) fails —
the truncation bound `|ψ_c(y)| ≤ 2c` is false and the auxiliary "density" can be negative — and
the theorems are proved here in full with a repaired construction (Euclidean truncation, small
tilts along coordinate directions, and a covariance inequality in place of the Cramér–Rao step),
for estimators unbiased in the linear regression model with finite variances; GLS attains the
bound. Eight printed errors are recorded in [corrections](docs/corrections.md), with Lean
counterexamples to the proof's bound, to the strict order (4.40) of the HC estimators and to the
second printed form of `R̄²`. Kinal's Theorem 4.3 is deferred (proposal decision 6). The project
depends on F1 (`EMFMatrixAlgebra`), Hayashi Chapter 1 (`HAYFiniteSampleOLS`) and Hansen
Chapters 2–3 (`HANConditionalExpectation`, `HANLeastSquaresAlgebra`). The library contains
**124 theorems**.

* **Sampling** (§§4.2–4.7): Assumption 4.1 with a product-measure instance (`Assumption41`),
  Definition 4.1 (`IsUnbiasedEst`), `E[Ȳ] = μ` and `var[Ȳ] = σ²/n` (`smp_sample_mean`), the dummy
  regressor with `P[ΣDᵢ = 0] = (1 − p)ⁿ > 0` (`smp_dummy_undefined`, `smp_dummy_instance`);
  random-sample conditioning `E[Yᵢ | X₁, …, Xₙ] = E[Yᵢ | Xᵢ] = Xᵢ'β` ((4.4), `eq_4_4`) and
  `D = diag(σ₁², …, σₙ²)` ((4.8), `eq_4_8`), from F3's conditional independence lemma.
* **Gauss–Markov without linearity** (§§4.8–4.9, §4.24): Theorems 4.4–4.5 (`theorem_4_4`,
  `theorem_4_5`), the unbiasedness class (`IsUnbiasedLR`), the repaired proof
  (`gm_tilt_identity`, `gm_cr_bound`, `gm_submodel_bound`, `gm_trunc_tendsto`), GLS attains the
  bound (`gm_gls_attains`, `gm_theorem_4_5_instance`), (4.14) (`eq_4_14`), the counterexamples to
  the printed proof (`gm_printed_psi_unbounded`, `gm_printed_bound_false`).
* **Moments of least squares** (§§4.5–4.12): (4.6), Theorems 4.1–4.2 (`theorem_4_1`,
  `theorem_4_2`, `theorem_4_2_sum`, `theorem_4_2_homo`), (4.9), (4.20)–(4.24) (`eq_4_20_4_21`,
  `eq_4_22`, `eq_4_23_4_24`, `mom_gls_diag`), residuals and prediction errors (`eq_4_25`,
  `eq_4_26_4_27`, `mom_loo_moments`, `eq_4_29`), `σ̂²`, `s²`, `σ̄²` (`eq_4_30`, `eq_4_31`,
  `eq_4_32`), Theorem 4.6 (`theorem_4_6`, `theorem_4_6_loo`).
* **Covariance estimation** (§§4.13–4.15): (4.35) and its bias (`eq_4_35`, `cov_hom_mean`,
  `cov_ratio_k1`, `cov_kurtosis_ge_one`), `V̂^ideal` (`cov_ideal_unbiased`), HC0–HC3
  (`eq_4_38_4_39`), (4.40) corrected (`eq_4_40`, `eq_4_40_printed_false`), HC0 biased down
  (`cov_hc0_bias`), (4.41) (`eq_4_41`), HC3 conservative (`cov_hc3_conservative`), Definition 4.2
  and (4.42) (`stdErr`, `eq_4_42`).
* **Sparse dummies, fit, multicollinearity** (§§4.16–4.20): `sparse_dummy`, `R̄²` and its printed
  form (`fit_rbarSq`, `fit_rbarSq_printed_false`, `fit_rbarSq_printed_instance`), `R̃² < 0`
  (`fit_rtildeSq_intercept`), `eq_4_20_var`, `eq_4_20_tendsto`.
* **Clustered sampling** (§4.21): (4.49) (`eq_4_49`), Theorem 4.7 (`theorem_4_7`), (4.51)–(4.52)
  (`eq_4_51`, `eq_4_52`), the Moulton factor (`eq_4_53`), (4.54) (`eq_4_54`,
  `cl_omegaTilde_unbiased`), `a_n` (`cl_adj_singletons`), (4.57)–(4.58) (`eq_4_57_4_58`).
* **Exercises** (§4.25): the analytic content of Exercises 4.1, 4.2, 4.4–4.7, 4.9–4.23
  (`exercise_4_1` … `exercise_4_23`).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| `HANLeastSquaresRegression/Sampling.lean` | 4 | Assumption 4.1, Definition 4.1, the sample mean, the dummy example |
| `HANLeastSquaresRegression/GaussMarkov.lean` | 23 | Theorems 4.4–4.5 with the repaired proof, GLS efficiency, counterexamples to §4.24 |
| `HANLeastSquaresRegression/Moments.lean` | 30 | Theorems 4.1, 4.2, 4.6; (4.6)–(4.32) |
| `HANLeastSquaresRegression/CovarianceEstimation.lean` | 20 | (4.35)–(4.42): classical, ideal and HC0–HC3 estimators, standard errors |
| `HANLeastSquaresRegression/MeasuresOfFit.lean` | 9 | §4.16 sparse dummies, §4.18 `R̄²`, `R̃²`, §4.20 multicollinearity |
| `HANLeastSquaresRegression/Clustering.lean` | 9 | §4.21: Theorem 4.7, (4.49)–(4.58), the Moulton factor |
| `HANLeastSquaresRegression/Exercises.lean` | 27 | Exercises 4.1–4.23 |
| `HANLeastSquaresRegression/RandomSample.lean` | 2 | (4.4) and (4.8): conditioning on the regressors of a random sample |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```

`scripts/verify.py` builds the library, elaborates all sources freshly in one file, and audits that
every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.
