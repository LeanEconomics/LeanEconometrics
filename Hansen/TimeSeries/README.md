# Hansen Chapter 14: Time Series, in Lean

This is the `Hansen/TimeSeries` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 14 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), cited by the
manuscript's printed pages (pp. 444–511). Run the commands below from this directory.
[Return to the library index](../../README.md).

Most of the chapter's stationarity, ergodicity, MDS, linear-process, ARMA and HAC material is
proved once in the foundation project `Foundations/ErgodicStationary` (F5) under Hansen's numbering
(Theorems 14.1–14.11, 14.16, 14.21, 14.23–14.25, 14.33–14.34); this project cites it and adds the
rest. The main new content is strong mixing: the mixing coefficients, finite-window
transformations (Theorem 14.12), the covariance inequalities of Theorem 14.13 (bounded, Davydov,
and the conditional-mean bound, plus a mean-square form), i.i.d. ⇒ strong mixing and ergodic
(Theorem 14.14), mixing ⇒ ergodic, the convergence of the long-run variance (14.17) and the mixing
CLT (Theorem 14.15, through Gordin's CLT, under a stronger summability condition). It also proves
the AR(2) stationarity triangle (Theorem 14.22), identification of AR(p) projections for
non-deterministic processes (Theorem 14.28), consistency of autoregressions (Theorem 14.29), the
time-series regression theorem (Theorem 14.35), the trend sums (Theorem 14.36), MA autocorrelations
and the analytic exercises. Five printed errors are corrected, with Lean counterexamples for
Exercises 14.7 and 14.10 and the Samuelson real-root condition, as recorded in
[corrections](docs/corrections.md); items not formalised are listed with reasons in the
[source map](docs/source-map.md). The library contains **114 theorems**.

* **Mixing** (§14.12): `alphaMix`, `IsStrongMixing`, `theorem_14_12` (with summation and rate
  forms), `theorem_14_13_1`–`theorem_14_13_3` and their σ-field forms `mix_cov_bdd_le`,
  `mix_cov_Lr_Lq`, `mix_condExp_L1`, `mix_condExp_L2`; `theorem_14_14`; `mix_ergodic`.
* **CLT for correlated observations** (§14.13): `eq_14_17_bound`, `eq_14_17`, `theorem_14_15`.
* **AR(2) and impulse responses** (§§14.24–14.26): `eq_14_33_det`, `theorem_14_22_iff`,
  `theorem_14_22`, `eq_14_32_stationary`, `samuelson_real_iff`, `exercise_14_9_a`,
  `exercise_14_10_a`.
* **Estimation** (§§14.29–14.31, 14.40): `theorem_14_28`, `theorem_14_29`, `theorem_14_35`,
  `theorem_14_35_mds`.
* **Proved in HAN15** (they need its vector mixing CLT; `Hansen/MultivariateTimeSeries`, module
  `TimeSeriesCompletions`): Theorems 14.30–14.32 and the mixing part of Theorem 14.35
  (`theorem_14_30`, `theorem_14_31`, `theorem_14_32`, `theorem_14_35_mixing`).
* **Time trends** (§14.42): `theorem_14_36`, `theorem_14_36_one`, `theorem_14_36_two`.
* **Moving averages and exercises**: `eq_maq_rho`, `ma1_rho_inv`, `ma2_rho_inv`,
  `exercise_14_6`, `exercise_14_7`, `exercise_14_11`–`exercise_14_13_c`, `exercise_14_16`.
* **Non-vacuity**: `theorem_14_15_instance`, `theorem_14_29_instance` (the i.i.d. Gaussian
  process on `ℤ`).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| `HANTimeSeries/Mixing.lean` | 29 | discrepancies, `α(ℓ)`, Theorem 14.12, Theorem 14.14 (`α(ℓ) = 0`), Theorem 14.13.1 (σ-field form) |
| `HANTimeSeries/MixingInequalities.lean` | 15 | (14.73), Davydov's inequality 14.13.2, 14.13.3, mean-square form |
| `HANTimeSeries/MixingErgodic.lean` | 9 | mixing ⇒ ergodic, Theorem 14.14, Theorem 14.13 for pair processes |
| `HANTimeSeries/MixingCLT.lean` | 8 | (14.17), Theorem 14.15 |
| `HANTimeSeries/AR2.lean` | 12 | AR(2) triangle, Theorem 14.22, Samuelson, impulse responses |
| `HANTimeSeries/Trends.lean` | 6 | Theorem 14.36 |
| `HANTimeSeries/Estimation.lean` | 14 | Theorems 14.28, 14.29, 14.35 |
| `HANTimeSeries/Exercises.lean` | 16 | MA(q)/MA(∞) autocorrelations, identification, Exercises 14.6–14.16 |
| `HANTimeSeries/Instances.lean` | 5 | non-vacuity instances |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```

`scripts/verify.py` builds the library, re-elaborates every module in a fresh audit file, checks
the inventory in `proof-manifest.json`, and audits the axioms of every theorem (only `propext`,
`Classical.choice` and `Quot.sound` are allowed).
