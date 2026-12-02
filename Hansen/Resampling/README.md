# Hansen Chapter 10: Resampling Methods, in Lean

This is the `Hansen/Resampling` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 10 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), cited by the
manuscript's pages (pp. 257–306). Run the commands below from this directory.
[Return to the library index](../../README.md).

The bootstrap draw is represented concretely: one product space carries independent uniform
indices for every bootstrap sample, independent of the data, so that the bootstrap probability
`P*` and expectation `E*` are explicit functions of the sample (the conditional law given the
sample). On this model the chapter's exact facts are proved: the jackknife variance of the mean
and its exact HC3 representation for least squares, the moments and cumulants of bootstrap
observations and of the bootstrap mean up to order six, the bootstrap universe's projection
coefficient, the wild bootstrap's HC0 variance, Rademacher and Mammen moments, and the exactness
of the percentile, BC and BCa intervals under Efron's transformation models. Convergence in
bootstrap probability and distribution (Definitions 10.1–10.2) are defined as convergence in
probability of conditional probabilities and expectations; the bootstrap central limit theorem for
the mean (Theorem 10.4) and for least squares (Theorem 10.18) are proved by a conditional
Lindeberg–Feller argument, F4's triangular-array CLT applied to the bootstrap draws along every
subsequence on which the sample moments converge. A portmanteau step in bootstrap probability
(bounded test functions continuous almost everywhere, through Lipschitz envelopes) gives the
bootstrap continuous mapping theorem (Theorem 10.5), the distribution-function form of
Definition 10.2 and a bootstrap Slutsky theorem; from these follow the bootstrap delta method and
smooth function model (Theorems 10.6–10.8), functions of the pairs bootstrap estimator and the
bootstrap t-ratio (Theorem 10.18), the consistency of the bootstrap variance under uniform square
integrability (Theorems 10.9, 10.11), and the asymptotic validity of the percentile and
percentile-t intervals and of the bootstrap t-test (Theorems 10.13, 10.14, 10.16), the last by a
concentration property of bootstrap quantiles that needs no uniqueness of the limit quantile.
Edgeworth refinements (Theorems 10.15 and 10.17) are deferred (proposal decision 6); Theorems
10.10, 10.12 and 10.19 (moment bounds by Rosenthal's and Bernstein's inequalities) are not
formalised. One printed claim is false and is corrected with a Lean
counterexample (the BCa exactness argument needs `1 + aψ(θ) > 0`), the printed Exercise 10.5 fails
for `c < 0`, and the claim that the percentile-t interval is not translation preserving is refuted;
all departures are in [corrections](docs/corrections.md), and every book item is located in the
[source map](docs/source-map.md). The project depends on F2 (`Inequalities`), F3
(`SamplingDistributions`), F4 (`Asymptotics`) and Hansen Chapters 3, 4 and 7. The library contains
**194 theorems**.

* **The bootstrap draw and bootstrap convergence** (§§10.6, 10.9, 10.12; Definitions 10.1–10.2,
  Theorem 10.1): `BootSpace`, `bootMeasure`, `bootIdx`, `boot_iIndepFun`, `boot_integral_comp`,
  `boot_prod_apply`, `BootTendstoInProb`, `BootTendstoInDistr`, `BootTendstoInDistrCdf`, the
  subsequence principle `boot_tendstoInDistr_of_control`, `theorem_10_1`.
* **Exact bootstrap moments** (§§10.6, 10.10–10.11, 10.25, 10.27): `eq_10_6` and its limit,
  `eq_10_10`–`eq_10_14`, `mom_cumulant`, `mom_prob_all_same`, `mom_dummy_example`,
  `mom_pstar_var`.
* **Jackknife** (§§10.3, 10.5): `jackVar`, `eq_10_2`, `eq_10_3`, `eq_10_5`.
* **Bootstrap CLT** (Theorem 10.4): the conditional Lindeberg step `clt_core`, `theorem_10_4`.
* **Bootstrap regression and the wild bootstrap** (§§10.27, 10.29): `eq_10_32`,
  `reg_normal_equations`, `trimmedBootCoef`, `reg_wild_moments`, `reg_wild_variance`,
  `reg_rademacher_moments`, `mammen`, `reg_mammen_moments`.
* **The pairs bootstrap for least squares** (Theorem 10.18): `bootOls`, `pb_wlln_core`,
  `pb_identity`, `pb_core`, `theorem_10_18`.
* **Consistency** (Theorems 10.2, 10.3, 10.20): `theorem_10_2`, `theorem_10_3`,
  `theorem_10_20`.
* **Bootstrap continuous mapping and Slutsky** (Theorem 10.5, Definition 10.2): `pmLower`,
  `pmUpper`, `pm_tendstoInMeasure_of_lipschitz`, `theorem_10_5`, `pm_continuous_map`,
  `pm_cdf_of_bootTendstoInDistr`, `pm_slutsky`, `pm_tight`.
* **Bootstrap WLLN, delta method and smooth function model** (Theorems 10.2, 10.6–10.8):
  `theorem_10_2_mean`, `dm_wlln_real`, `dm_core`, `theorem_10_6`, `theorem_10_6_gaussian`,
  `theorem_10_7`, `theorem_10_8`.
* **Functions of the pairs bootstrap estimator** (Theorem 10.18): `theorem_10_18_theta`,
  `theorem_10_18_t`, `theorem_10_18_t_hc0`.
* **Bootstrap variance** (Theorems 10.9, 10.11): `BootUnifSqIntegrable`, `var_moment`,
  `theorem_10_9`, `theorem_10_9_B`, `theorem_10_11`, `var_instance`.
* **Asymptotic validity of percentile intervals and tests** (Theorems 10.13, 10.14, 10.16):
  `bootQuantile`, `qt_quantile_spec`, `qt_concentration`, `qt_two_sided`, `qt_one_sided_gt`,
  `theorem_10_13`, `theorem_10_14`, `theorem_10_16`, `theorem_10_16_quantile`.
* **Exact coverage of percentile-type intervals** (§§10.16–10.18): `int_percentile_exact`,
  `int_bc_exact`, `int_bca_exact`, `int_bca_printed_false`.
* **Exercises**: `bootVar` (10.7), `IsSampleQuantile`, `ex_quantile_strictMono`, Exercises 10.1,
  10.2, 10.4, 10.5, 10.6, 10.11, 10.12, 10.13; `exercise_10_10`, `exercise_10_16_b`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [`Basic`](HANResampling/Basic.lean) | 16 | The bootstrap draw on a product space, Definitions 10.1–10.2, the subsequence principle, Theorem 10.1 (§§10.6, 10.9, 10.12) |
| [`Moments`](HANResampling/Moments.lean) | 23 | (10.6), (10.10)–(10.14), all-equal and dummy probabilities, the variance of `p*` (§§10.6, 10.10–10.11, 10.25, 10.27) |
| [`Jackknife`](HANResampling/Jackknife.lean) | 8 | (10.1)–(10.5), the jackknife and HC3 (§§10.3, 10.5) |
| [`CLT`](HANResampling/CLT.lean) | 14 | The conditional Lindeberg step and Theorem 10.4 (§§10.12, 10.31) |
| [`Regression`](HANResampling/Regression.lean) | 13 | (10.32)–(10.34), the wild bootstrap, Rademacher and Mammen laws (§§10.27, 10.29) |
| [`PairsBootstrap`](HANResampling/PairsBootstrap.lean) | 19 | The bootstrap WLLN and Theorem 10.18 for least squares (§10.28) |
| [`Consistency`](HANResampling/Consistency.lean) | 6 | Theorems 10.2, 10.3 and 10.20 (§§10.12, 10.31) |
| [`Intervals`](HANResampling/Intervals.lean) | 13 | Exact percentile, BC and BCa intervals; the BCa correction (§§10.16–10.18) |
| [`Exercises`](HANResampling/Exercises.lean) | 11 | (10.7), sample quantiles, Exercises 10.1–10.13 (§10.32) |
| [`Portmanteau`](HANResampling/Portmanteau.lean) | 20 | Lipschitz envelopes, Theorem 10.5, the distribution-function form of Definition 10.2, bootstrap Slutsky (§10.12) |
| [`Delta`](HANResampling/Delta.lean) | 17 | Theorem 10.2 (`Ȳ* →p* μ`), Theorems 10.6–10.8 (§10.12) |
| [`PairsInference`](HANResampling/PairsInference.lean) | 7 | Theorem 10.18, `θ̂*` and the bootstrap t-ratio (§10.28) |
| [`Quantiles`](HANResampling/Quantiles.lean) | 16 | Bootstrap quantiles, Theorems 10.13, 10.14, 10.16 (§§10.16, 10.19, 10.21) |
| [`Variance`](HANResampling/Variance.lean) | 7 | Theorems 10.9 and 10.11 (§§10.13–10.14) |
| [`ExercisesB`](HANResampling/ExercisesB.lean) | 4 | Exercises 10.10 and 10.16 (§10.32) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
