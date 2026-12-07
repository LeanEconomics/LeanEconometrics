# Hansen Chapter 15: Multivariate Time Series, in Lean

This is the `Hansen/MultivariateTimeSeries` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 15 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), cited by the
manuscript's printed pages (pp. 512–548). Run the commands below from this directory.
[Return to the library index](../../README.md).

The chapter's vector linear processes, VAR(p) companion form and long-run variance algebra are
proved once in the foundation project `Foundations/ErgodicStationary` (F5), its least squares
theory in Hayashi's Chapters 2, 4 and 6 and Hansen's Chapters 11 and 14; this project cites them
and adds the rest: multivariate projection and white noise (Theorem 15.1, Definition 15.1),
stationarity and ergodicity of vector linear processes (Theorem 15.4), the MA/AR recursion with
`Θ(z) = A(z)⁻¹` as a two-sided power-series inverse (Theorem 15.5), impulse responses, VAR(1) and
VAR(p) stationarity from the root condition with the MA(∞) solving the VAR (Theorems 15.6–15.7),
identification `Q > 0` (Theorem 15.8), consistency and asymptotic normality of least squares under
MDS errors (Theorems 15.9–15.10), a vector strong-mixing CLT and the misspecified-VAR theorem
(Theorem 15.11), predictive regressions and local projections (Theorem 15.12), orthogonalised
shocks, Cholesky uniqueness, forecast error decompositions, structural VAR identification
(Blanchard–Perotti, Keating), long-run restrictions, proxy SVARs, dynamic factor algebra, and the
analytic exercises. It also completes Hansen's Chapter 14 where the vector mixing CLT or extra
work was needed (Theorems 14.30–14.32 and the mixing part of Theorem 14.35; HAN14 cannot import
this project). The printed errors are corrected, with Lean counterexamples where the
printed claim is false (notably: cumulative and long-run responses must sum from `ℓ = 0`, and
Keating's system needs `a_41 ≠ −1` besides `a_31 ≠ 0`), as recorded in
[corrections](docs/corrections.md); items not formalised (the vector Wold decomposition,
Theorem 15.13) are listed with reasons in the [source map](docs/source-map.md). The library
contains **239 theorems**.

* **Projection** (§15.3): `theorem_15_1`, `IsMultWhiteNoise`, `mwn_isVecWhiteNoise`.
* **Moving averages and impulse responses** (§§15.4–15.5): `theorem_15_4`, `theorem_15_5`,
  `ma_mul_left`, `ma_mul_right`, `ma_coef_eq_varPsi`, `irf_eq_theta`, `cirf_tendsto_longRun`,
  `longRun_from_one_ne`.
* **VAR stationarity** (§§15.6–15.7): `var_stable_of_roots`, `var_solution`, `theorem_15_6`,
  `theorem_15_7`.
* **Estimation** (§§15.8–15.12): `theorem_15_8`, `theorem_15_9`, `theorem_15_10`,
  `asy_homoskedastic`, `asy_vrobust_consistent`, `mclt_vector`, `theorem_15_11`.
* **Predictive regressions** (§§15.14–15.17): `theorem_15_12`, `theorem_15_12_orth`,
  `pred_local_projection`, `pred_two_printed_false`.
* **Structural VARs** (§§15.18–15.30): `svar_chol_unique`, `oirf`, `svar_fevd_sum_one`,
  `svar_recursive_last`, `eq_15_23`, `svar_bp_identified`, `svar_keating_identified`,
  `svar_keating_printed_false`, `eq_15_25`, `svar_lr_unique`, `svar_proxy_iv`, `eq_15_36`.
* **Chapter 14 completions** (§§14.31–14.33, 14.40): `theorem_14_30`, `theorem_14_31`,
  `theorem_14_32`, `theorem_14_35_mixing`, `tsc_ols_normal_of_clt`, `tsc_asFilt_memLp`
  (Minkowski), `tsc_ar_projErr` (MDS errors ⇒ not purely deterministic), `tsc_ar_mds`.
* **Exercises**: `exercise_15_1_a`–`exercise_15_20_b`.
* **Non-vacuity**: `mwn_instance`, `asy_instance`, `mclt_vector_instance`,
  `theorem_15_11_instance`, `theorem_14_32_instance`, `theorem_14_35_mixing_instance`,
  `theorem_14_31_instance` (the i.i.d. Gaussian process on `ℤ`).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| `HANMultivariateTimeSeries/Projection.lean` | 13 | multivariate projection, Theorem 15.1, Definition 15.1 |
| `HANMultivariateTimeSeries/MovingAverage.lean` | 23 | Theorems 15.4–15.5, `Θ(z) = A(z)⁻¹`, IRF, CIRF, long-run matrix |
| `HANMultivariateTimeSeries/VAR.lean` | 10 | companion eigenvalues and roots, Theorems 15.6–15.7 |
| `HANMultivariateTimeSeries/Structural.lean` | 50 | orthogonalised shocks, Cholesky, OIRF, FEVD, SVAR identification, long-run restrictions, proxy SVAR, factor models |
| `HANMultivariateTimeSeries/Predictive.lean` | 11 | companion iteration, Theorem 15.12, local projections |
| `HANMultivariateTimeSeries/Exercises.lean` | 46 | Exercises 15.1–15.12, 15.17, 15.18, 15.20 |
| `HANMultivariateTimeSeries/Regression.lean` | 20 | (15.5)–(15.8), Theorems 15.8–15.9 |
| `HANMultivariateTimeSeries/Asymptotics.lean` | 28 | Theorem 15.10, (15.9)–(15.11), AIC, instance |
| `HANMultivariateTimeSeries/MixingCLT.lean` | 17 | vector mixing CLT, Theorem 15.11 |
| `HANMultivariateTimeSeries/TimeSeriesCompletions.lean` | 21 | Hansen Theorems 14.30–14.32, 14.35 (mixing part), Minkowski for linear processes, instances |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```

`scripts/verify.py` builds the library, re-elaborates every module in a fresh audit file, checks
the inventory in `proof-manifest.json`, and audits the axioms of every theorem (only `propext`,
`Classical.choice` and `Quot.sound` are allowed).
