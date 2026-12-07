# Hansen Chapter 23: Nonlinear Least Squares, in Lean

This is the `Hansen/NonlinearLeastSquares` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 23 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), cited by the
manuscript's printed pages (pp. 772–788). Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 23 treats nonlinear least squares for `Y = m(X, θ) + e`, `E[e | X] = 0`: the Box–Cox,
CES and regression kink models, identification and estimation, consistency and asymptotic
normality (Theorems 23.1–23.2), covariance estimation, nonlinear panels, threshold models and
tests for nonlinear components. Following the programme's decision 1, Theorems 23.1 and 23.2 are
corollaries of Hansen's Theorems 22.3 and 22.4 (`Hansen.MEstimators`, proved in F6): Chapter 23
verifies their conditions for `ρ = (Y − m(X, θ))²` (the envelope `2Y² + 2m̄²`, the population
Hessian `2Q` under `E[e | X] = 0`, the score variance `4Ω`), with non-vacuity instances. New here
are the model calculus (the Box–Cox derivative at `λ = 0`, the Cobb–Douglas and Leontief limits of
CES, the kink slopes), concentration, the corrected Hessian (23.10) by differentiation under the
integral sign, the threshold algebra, the quantiles of the limit law `ξ` with certified bounds on
`c.95` and `c.99`, the sup-F duality, the bootstrap invariance, and the exercises. Four printed
errors are corrected with Lean counterexamples or proofs: the Box–Cox `m_θ` omits `β₁` (p. 778),
the kink restriction should be `α₂ + β₂γ = 0` (p. 780), (23.10) evaluates `m_θθ` at `θ₀` instead
of `θ` (p. 787), and the bootstrap invariance is in `β`, not `δ` (p. 786); Exercise 23.10's `β₇`
is `γ`. The threshold distribution theory (Chan 1993, Hansen 2000, Hansen 1996) is deferred
(proposal decision 6). Printed errors and departures are in [corrections](docs/corrections.md).
The library contains **112 theorems**.

* **Models** (§§23.1, 23.3): Box–Cox (`boxCox`, `boxCox_continuousAt_zero`, `boxCox_hasDerivAt`,
  `boxCox_hasDerivAt_zero`), CES (`ces`, `eq_23_3`, `ces_tendsto_cobbDouglas`,
  `ces_tendsto_leontief`), the kink function (`kinkFn`, `kink_slope_left`, `kink_slope_right`),
  concentration (`concentration`, `concentration_converse`).
* **Identification and consistency** (§§23.2–23.4): (23.5) (`eq_23_5`, `eq_23_5_identified`),
  Theorem 23.1 (`theorem_23_1`, `theorem_23_1_cr`, `theorem_23_1_instance`).
* **Asymptotic normality** (§§23.4, 23.10): Theorem 23.2 (`theorem_23_2`,
  `theorem_23_2_instance`), the homoskedastic case, the proof steps (`theorem_23_2_psi`,
  `theorem_23_2_cs`, `theorem_23_2_S`) and the corrected (23.10) (`eq_23_10`,
  `eq_23_10_printed_false`).
* **Covariance estimation** (§23.5): the corrected Box–Cox `m_θ` (`boxCox_mtheta_*`), `Q̂`, `Ω̂`,
  `V̂`, `V̂⁰` (23.6), positive semidefinite.
* **Panels** (§23.6): (23.7)–(23.8) (`eq_23_7`, `eq_23_7_not_within_regressor`, `eq_23_8`).
* **Threshold models and tests** (§§23.7–23.8): `threshold_full`, `threshold_continuousAt_iff`,
  `kink_eq_threshold`, the law `ξ` (`xiCdf`, `xiQuantile_spec`, `xi_c95`, `xi_c99`),
  `ci_threshold_eq`, `fStat_max`, `fStat_shift_invariant`.
* **Exercises** 23.1–23.7 and 23.10 (analytic parts).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| `HANNonlinearLeastSquares/Models.lean` | 23 | §§23.1, 23.3: Box–Cox, CES, regression kink, concentration |
| `HANNonlinearLeastSquares/Consistency.lean` | 11 | §§23.2–23.4, 23.10: NLLS criterion, (23.5), Theorem 23.1 and its instance |
| `HANNonlinearLeastSquares/Normality.lean` | 17 | §§23.4, 23.10: Theorem 23.2 and its instance, homoskedasticity, (23.10) |
| `HANNonlinearLeastSquares/Covariance.lean` | 10 | §23.5: Box–Cox `m_θ`, (23.6) |
| `HANNonlinearLeastSquares/Panel.lean` | 3 | §23.6: (23.7)–(23.8) |
| `HANNonlinearLeastSquares/Threshold.lean` | 22 | §§23.7–23.8: threshold algebra, `ξ` and its quantiles, `F` statistic |
| `HANNonlinearLeastSquares/Exercises.lean` | 26 | Exercises 23.1–23.7, 23.10 |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```
