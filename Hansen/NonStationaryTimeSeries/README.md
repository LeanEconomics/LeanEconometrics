# Hansen Chapter 16: Non-Stationary Time Series, in Lean

This is the `Hansen/NonStationaryTimeSeries` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 16 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), cited by the
manuscript's printed pages (pp. 549–600). Run the commands below from this directory.
[Return to the library index](../../README.md).

The chapter's unit-root theory overlaps Hayashi's Chapters 9 and 10, which are proved in
`Hayashi/UnitRoots` (HAY9) and `Hayashi/Cointegration` (HAY10); this project cites them, together
with Meyn–Tweedie's martingale functional CLT and Wiener measure on `C([0,1], ℝ)`
(DynamicProgramming `LimitTheorems`), the foundation projects `Foundations/Asymptotics` (F4) and
`Foundations/ErgodicStationary` (F5), and Hansen's reduced-rank regression (Theorem 11.7, HAN11),
and adds the rest. Paths are polygonal paths in `C[0,1]` rather than Hansen's step functions in
`D[0,1]`; a vector path in `C([0,1], ℝ^m)` is the vector of its coordinate paths.
Proved: Brownian motion (Definition 16.1) and the FCLT for strictly
stationary ergodic martingale difference sequences (Theorem 16.1), the Beveridge–Nelson
decomposition under Hansen's own coefficient condition (16.1) (Theorem 16.2) and the FCLT for
linear unit-root processes (Theorem 16.3); orders of integration and long-run variances of ARMA
processes; means, sub-sample means and trend regressions of unit-root processes; the demeaned,
detrended and first-difference detrended limits (Theorem 16.5); the stochastic integral as a
probability limit of Riemann–Stieltjes sums with Itô's `∫W dW = ½(W(1)² − 1)` proved from the
quadratic variation of Brownian motion (Definition 16.4, Theorem 16.8); the scalar Theorems
16.6–16.7; the Dickey–Fuller coefficient and t limits without and with intercept and trend
(Theorems 16.9–16.11); sample covariances of integrated and stationary series (Theorem 16.12); the
unit-root coefficient of an AR(p) and the ADF test without and with intercept (Theorems
16.13–16.14); both KPSS statistics (Theorem 16.15); spurious regression of independent random
walks (correlation, slope and t-ratio limits, divergence of the t-ratio); the cointegration
algebra (Definition 16.5, Theorem 16.17, Theorem 16.18 for a finite-order VECM); Johansen's MLE
and likelihood ratio (Theorem 16.21) and the trace limit for `m = 1` (Theorem 16.22, scalar);
the vector functional CLT in `C([0,1], ℝ^m)` (Theorems 16.1 and 16.3, vector Brownian motion),
the vector stochastic integral `∫W dW'` and the vector Theorem 16.6, the almost sure
invertibility of `∫WW'`, Theorem 16.16 for `p = 1` and Theorem 16.22 for `r = 0` in trace form;
and the analytic exercises. The printed errors are corrected, with Lean counterexamples where the
printed claim is false (notably: Theorem 16.14's Case 2 process must be `W − ∫W`, not
`W − r∫W`; the KPSS2 bridge needs `(∫XX')⁻¹`, not a transpose; the signs in Theorem 16.17 parts 3
and 5), as recorded in [corrections](docs/corrections.md); items not formalised (the mixing FCLT,
Theorems 16.19–16.20, the general Theorems 16.6 and 16.22) are listed with reasons
in the [source map](docs/source-map.md). The library contains **440 theorems**.

* **Partial sums and Brownian motion** (§16.2): `def_16_1_zero`, `def_16_1_law`,
  `def_16_1_increment`, `def_16_1_continuous`, `theorem_16_1_std`, `theorem_16_1`, `psp_marginal`,
  `psp_initial`, `psp_max_jump`.
* **Beveridge–Nelson and the FCLT** (§§16.3–16.4): `IsBNSummable`, `bns_of_oneSummable`,
  `eq_16_2`, `theorem_16_2`, `theorem_16_2_vec`, `bn_ma1`, `theorem_16_3`, `theorem_16_3_iid`,
  `eq_16_5`.
* **Orders of integration** (§16.5): `trdIsI0`, `trdIsI`, `trdIsFullRankI0`, `trd_whiteNoise_I0`,
  `trd_randomWalk_I1`, `trd_ma_lrv`, `trd_overdiff`, `trd_arma_lrv`, `trd_arma_I1`, `trd_var_lrv`.
* **Means, trends, demeaning and detrending** (§§16.6–16.7): `trd_sampleMean`,
  `trd_subsampleMeans`, `trd_design_limit`, `trd_design_inv`, `trd_trend_regression`,
  `theorem_16_5_1`, `theorem_16_5_2`, `theorem_16_5_3`, `theorem_16_5_rw`.
* **Stochastic integrals** (§16.8, Theorem 16.8): `def_16_4`, `sti_qv_tendsto`, `theorem_16_8`,
  `sti_demean_int`, `sti_detrend_int`, `theorem_16_6`, `theorem_16_6_joint`, `theorem_16_7`,
  `theorem_16_7_lambda`.
* **Dickey–Fuller** (§§16.9–16.10): `theorem_16_9`, `theorem_16_10`, `theorem_16_10_dof`,
  `theorem_16_11_rho_mu`, `theorem_16_11_t_mu`, `theorem_16_11_rho_tau`, `theorem_16_11_t_tau`.
* **Integrated × stationary covariances** (§16.11): `theorem_16_12`, `theorem_16_12_rw`.
* **AR(p) with a unit root, ADF** (§§16.12–16.13): `eq_16_7`, `eq_16_7_B3`, `eq_16_9_G`,
  `theorem_16_13_rho`, `theorem_16_14_case1`, `theorem_16_14_case2`,
  `theorem_16_14_case2_printed_false`, `dfh_pvalue_adf`.
* **KPSS** (§16.14): `theorem_16_15_1`, `theorem_16_15_1_lm`, `theorem_16_15_2`,
  `theorem_16_15_2_mds`, `kpss_V2_eq`, `kpss_V2_printed_false`.
* **Spurious regression** (§16.15): `spr_tendstoInDistribution_prod`, `spr_joint_fclt`,
  `spr_rho_tendsto`, `spr_beta_tendsto`, `spr_t_tendsto`, `spr_cs_null`, `spr_t_diverge`,
  `eq_16_12`, `eq_16_13`.
* **Non-stationary VARs and cointegration** (§§16.16–16.18): `eq_16_14`, `eq_16_15`,
  `coi_IsCoint`, `theorem_16_17_part1`–`theorem_16_17_part5`, `theorem_16_17_part4_vecm`,
  `theorem_16_17_part3_printed_false`, `theorem_16_17_part5_printed_false`, `coi_part3_Dz`,
  `theorem_16_18`, `coi_trend_model2`, `coi_trend_model4`, `coi_trend_model5`.
* **Johansen** (§§16.20–16.21): `theorem_16_21_min`, `theorem_16_21_argmin`,
  `theorem_16_21_loglik`, `theorem_16_21_printed_const_false`, `theorem_16_21_printed_det_false`,
  `joh_LR`, `joh_log_approx`, `theorem_16_22_scalar`.
* **Exercises**: `exercise_16_1_a_mean`–`exercise_16_11`.
* **Non-vacuity**: `ins16_gaussian_mds`, `ins16_gaussian_mds_int`, `ins16_theorem_16_1`,
  `ins16_theorem_16_3`, `ins16_theorem_16_9`, `spr_gaussian_hyps`, `coi_part3_instance`,
  `theorem_16_18_instance`, `joh_instance` (i.i.d. Gaussian sequences and explicit matrices).

* **Vector paths and vector Brownian motion** (§16.2): `vfcFidi`, `vfc_ext_of_fidi`,
  `vfc_isTight_pi`, `vfc_tendstoInDistribution_of_tight_of_fidi`, `vfcWiener`, `vfcLin`,
  `vfc_fidi_law`, `def_16_1_vec_zero`, `def_16_1_vec_law`, `def_16_1_vec_increment`,
  `def_16_1_vec_unique`.
* **Vector FCLT** (§§16.2–16.4): `vfc_fidi_clt`, `theorem_16_1_vec`, `theorem_16_1_vec_initial`,
  `theorem_16_3_vec`.
* **Vector stochastic integrals** (§16.8): `vsiIto`, `vsi_integral_incr_sq`, `vsi_ito_dyadic`,
  `vsl_tendstoInDistribution_of_approx`, `vsl_E1_small`, `vsl_E2_tendsto`, `theorem_16_6_vec`.
* **Non-stationary VARs and the trace test** (§§16.16, 16.21): `vgr_ae_det_ne_zero`,
  `vur_moments_tendsto`, `theorem_16_16_p1`, `theorem_16_22_trace`; instances `vins_hyps`,
  `vins_theorem_16_16_p1`, `vins_theorem_16_22_trace`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| `HANNonStationaryTimeSeries/PartialSums.lean` | 11 | partial-sum process, Definition 16.1, Theorem 16.1 |
| `HANNonStationaryTimeSeries/BeveridgeNelson.lean` | 9 | Assumption 16.1, (16.1)–(16.4), Theorem 16.2, MA(1) example |
| `HANNonStationaryTimeSeries/FunctionalCLT.lean` | 8 | Theorem 16.3, (16.5) |
| `HANNonStationaryTimeSeries/Trends.lean` | 42 | Definitions 16.2–16.3, long-run variances, §16.6 means and trends, Theorem 16.5 |
| `HANNonStationaryTimeSeries/Covariances.lean` | 5 | Theorem 16.12 |
| `HANNonStationaryTimeSeries/KPSS.lean` | 21 | KPSS1, KPSS2, Theorem 16.15 |
| `HANNonStationaryTimeSeries/StochasticIntegral.lean` | 34 | Definition 16.4, Theorems 16.6–16.8, `∫W* dW`, `∫W** dW` |
| `HANNonStationaryTimeSeries/Cointegration.lean` | 35 | (16.14)–(16.15), Definition 16.5, Theorems 16.17–16.18, trend models |
| `HANNonStationaryTimeSeries/Johansen.lean` | 13 | Theorem 16.21, `LR(r)` |
| `HANNonStationaryTimeSeries/DickeyFuller.lean` | 39 | Theorems 16.9–16.11, (16.6)–(16.9), Theorems 16.13–16.14, p-values, Theorem 16.22 (scalar) |
| `HANNonStationaryTimeSeries/Instances.lean` | 8 | Gaussian instance of the m.d.s. hypotheses, Theorems 16.1, 16.3, 16.9 |
| `HANNonStationaryTimeSeries/Exercises.lean` | 29 | Exercises 16.1–16.11 |
| `HANNonStationaryTimeSeries/Spurious.lean` | 60 | §16.15 spurious regression, (16.10)–(16.13) |
| `HANNonStationaryTimeSeries/VectorPaths.lean` | 23 | vector paths, uniqueness, product tightness, Prokhorov, vector Brownian motion, Definition 16.1 (vector) |
| `HANNonStationaryTimeSeries/VectorFCLT.lean` | 18 | Theorems 16.1 and 16.3, vector |
| `HANNonStationaryTimeSeries/VectorStochInt.lean` | 27 | `∫W dW'` (Definition 16.4, vector) |
| `HANNonStationaryTimeSeries/VectorStochIntLimit.lean` | 22 | Billingsley's approximation theorem, Theorem 16.6 (vector) |
| `HANNonStationaryTimeSeries/VectorGram.lean` | 10 | almost sure invertibility of `∫WW'` |
| `HANNonStationaryTimeSeries/VectorUnitRoot.lean` | 17 | joint sample moments, Theorem 16.16 (`p = 1`), Theorem 16.22 (`r = 0`, trace) |
| `HANNonStationaryTimeSeries/VectorInstances.lean` | 9 | Gaussian instances of the vector theorems |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```

`scripts/verify.py` builds the library, re-elaborates every module in a fresh audit file, checks
the inventory in `proof-manifest.json`, and audits the axioms of every theorem (only `propext`,
`Classical.choice` and `Quot.sound` are allowed).
