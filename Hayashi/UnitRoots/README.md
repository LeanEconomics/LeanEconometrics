# Hayashi Chapter 9: Unit-Root Econometrics, in Lean

This is the `Hayashi/UnitRoots` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 9 of Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), pp. 557–622, cited
by the book's printed pages; every formula was read from the page images. Run the commands below
from this directory. [Return to the library index](../../README.md).

The heart of the chapter is Proposition 9.2, the joint limits of the sample moments
`T⁻²Σξ²_{t−1}`, `T⁻¹ΣΔξ_tξ_{t−1}` and their demeaned and detrended versions as functionals of a
Wiener process, which the book cites to Stock (1994). It is proved here in the book's generality
(driftless I(1) processes with linear I(0) increments, one-summable coefficients and i.i.d. white
noise) by the route the book indicates: the Beveridge–Nelson decomposition (Proposition 9.1),
Donsker's functional CLT and the continuous mapping theorem on `C[0,1]`. The FCLT is a corollary
of Meyn–Tweedie's martingale FCLT (DynamicProgramming `LimitTheorems`, `theorem_D_6_4`), whose
`wienerMeasure` is the law of the standard Wiener process of Definition 9.3. All six statistics are
polynomials in five sample moments of `ξ/√T` and in nuisance quantities; the moments are within
`O_p(T^{−1/2})` of continuous path functionals of the partial-sum process (Riemann bounds for
polygonal paths), so the FCLT, Slutsky's theorem and the converging-together lemma give the joint
convergence. The Dickey–Fuller statistics are ratios whose denominators are almost surely positive
in the limit (`∫W² > 0` etc., proved from the Gaussian laws of Wiener measure), and continuous
mapping with a null discontinuity set (F4) gives Propositions 9.3–9.5 for the `ρ` and `t` tests,
for random walks with any initial value and, for the regression with trend, with or without drift,
and the corresponding limits for every driftless I(1) process satisfying the FCLT (Review Question
9.3.2 and Analytical Exercises 2–3). The augmented Dickey–Fuller tests of §9.4 are proved for
ARIMA(p, 1, 0) processes with general `p` without intercept (Proposition 9.6) and with intercept
(Proposition 9.7), by a generic limit theorem for the augmented autoregression (`adf_limit`): the
normal equations give `T(ρ̂ − 1)` exactly as a ratio of rescaled moments, and the
Beveridge–Nelson reduction of Analytical Exercise 4, the ergodic theorem for functions of the
innovations and stochastic-order bounds supply its hypotheses, so the joint convergence of
`(A_T, c_T)` (Chan–Wei, footnote 5) is not needed. The regression with intercept reduces to the
demeaned regression by Frisch–Waugh (the OLS algebra of Hayashi Ch 1). Proposition 9.8 and
the `√T`-normality of `ζ̂` ((9.4.21), (9.4.27)) are not formalised (see the
[source map](docs/source-map.md)). Printed errors are corrected, with a Lean counterexample for
the Sargan–Bhargava statistic (`SB = 1/(T·DW)`, not `1/DW`) and the failure of (9.2.18) for
`ξ_0 ≠ 0`; all departures are in the [corrections](docs/corrections.md). The project depends on
F1 (`EMFMatrixAlgebra`), F4 (`EMFAsymptotics`), F5 (`EMFErgodicStationary`), Hayashi Ch 1
(`HAYFiniteSampleOLS`) and `LimitTheorems`. The library contains **279 theorems**.

* **The Wiener process** (Def 9.3, (9.2.15), (9.2.17)): `def_9_3_zero`, `def_9_3_increment`,
  `def_9_3_one`, path functionals `wInt`, `wLinInt`, `wSqInt` and their continuity,
  `demeanPath`, `detrendPath` with `a`, `d` as `L²` projection coefficients, and the a.s.
  positivity of `∫W²`, `∫(W^μ)²`, `∫(W^τ)²`.
* **FCLT** (p. 568): Riemann bounds for polygonal paths (`psum_*`), Donsker's theorem
  (`fclt_iid`), the FCLT for I(1) samples with negligible remainder (`fclt_I1`).
* **Sample moments** ((9.2.14), (9.2.16)): `urSq`, `urCross`, `demeanSeq`, `detrendSeq` with the
  OLS normal equations, Review Questions 9.2.4–9.2.5.
* **Proposition 9.2**: `prop_9_2_of_fclt`, `prop92_base_of_fclt`, `prop_9_2_randomWalk`,
  and in full generality `prop_9_2` with `fclt_linearI1`.
* **Beveridge–Nelson** (Def 9.2, (9.2.5)–(9.2.7), Prop 9.1, AE 7, RQs 9.2.1, 9.2.3):
  `exercise_9_7`, `eq_9_2_5`, `eq_9_2_6_ae`, `prop_9_1`, `prop_9_1_eta`.
* **Dickey–Fuller** (§9.3, Props 9.3–9.5): `prop_9_3_rho`, `prop_9_3_t`, `prop_9_4_rho`,
  `prop_9_4_t`, `prop_9_5_rho`, `prop_9_5_t`, the general-I(1) versions `df_*_of_fclt`, the OLS
  algebra (9.3.2)–(9.3.8) and the invariance to `α`, `y_0` and `(α, δ)`.
* **Trends** (§9.1): I(−1) and footnote 1, levels (9.1.4), forecasts (9.1.8)–(9.1.13).
* **Review questions and exercises**: RQs 9.1.1, 9.2.1–9.2.5, 9.3.1–9.3.7, 9.4.1–9.4.3, 9.4.5;
  AEs 1, 2, 3, 6, 7; (9.2.18), (9.2.19); the limit of Empirical Exercise (f).
* **ADF algebra** (§9.4): (9.4.4)–(9.4.5), the scaling matrix (9.4.10)–(9.4.13), (9.4.18),
  Review Questions 9.4.1–9.4.2, the stationarity sign `φ(1) > 0`.
* **ADF regression** ((9.4.8)–(9.4.13), (9.4.23)): `adfDesign`, `adfRhoHat`, `adfZetaHat`,
  `adfTStat`, `adf_ols_null`; with deterministic regressors (Frisch–Waugh) `adfDesignD`,
  `adfd_coef_eq`, `adfd_t_eq`.
* **ADF limit theorem** ((9.4.13)–(9.4.24)): `adf_limit` (`T(ρ̂ − 1)`, `ζ̂`, `s²`, `t`, ADF `ρ`).
* **Propositions 9.6–9.7**: `prop_9_6` (general `p`), `prop_9_7`, Analytical Exercises 4–5
  (`exercise_9_4`, `exercise_9_5`), (9.4.18) for general `p` (`eq_9_4_18_general`), (9.4.19)
  (`eq_9_4_19`), Review Question 9.4.4 (`review_9_4_4`); instances `adf_instance`,
  `prop_9_6_arima110`, `prop_9_7_arima110`.
* **Further**: the `(3, 3)` element of `(X'X)⁻¹` in the trend regression (`adfx_trend_inv33`),
  Example 9.2's arithmetic (`example_9_2_rho`), Analytical Exercise 6(b) for `Z_t`
  (`exercise_9_6_b_t`), Review Question 9.3.5(b) (`review_9_3_5_b`).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [`WienerProcess`](HAYUnitRoots/WienerProcess.lean) | 36 | Def 9.3, path functionals, (9.2.15), (9.2.17), a.s. positive denominators (pp. 567–570) |
| [`PartialSumProcess`](HAYUnitRoots/PartialSumProcess.lean) | 10 | Riemann bounds for polygonal paths, Donsker's FCLT, the FCLT for I(1) samples (p. 568) |
| [`SampleMoments`](HAYUnitRoots/SampleMoments.lean) | 10 | (9.2.14), (9.2.16), summation identities, RQs 9.2.4–9.2.5 (pp. 568–572) |
| [`Proposition92`](HAYUnitRoots/Proposition92.lean) | 18 | Proposition 9.2 from the FCLT; the random-walk case (pp. 570–572) |
| [`DickeyFuller`](HAYUnitRoots/DickeyFuller.lean) | 18 | Generic DF limits, (9.3.2)–(9.3.9), Proposition 9.3 (pp. 573–577) |
| [`DickeyFullerTrend`](HAYUnitRoots/DickeyFullerTrend.lean) | 34 | Intercept and trend regressions, AEs 2(a),(e), 3(a), Propositions 9.4–9.5, invariance (pp. 577–583) |
| [`BeveridgeNelson`](HAYUnitRoots/BeveridgeNelson.lean) | 14 | Def 9.2, (9.2.5)–(9.2.7), Proposition 9.1, AE 7, RQs 9.2.1, 9.2.3 (pp. 563–566) |
| [`LinearI1`](HAYUnitRoots/LinearI1.lean) | 9 | FCLT for linear I(1) processes, Proposition 9.2 in full, RQ 9.3.2, instance (pp. 564–572) |
| [`Trends`](HAYUnitRoots/Trends.lean) | 13 | §9.1, RQ 9.1.1, footnote 1, forecasts, (9.3.12), (9.3.18) (pp. 557–563, 578–581) |
| [`ReviewQuestions`](HAYUnitRoots/ReviewQuestions.lean) | 12 | RQ 9.2.2, RQs 9.3.1–9.3.7 (pp. 572, 583–585) |
| [`Exercises`](HAYUnitRoots/Exercises.lean) | 10 | AEs 1, 2(d), 6; (9.2.18), (9.2.19); EE (f) (pp. 571–572, 605–618) |
| [`AugmentedDF`](HAYUnitRoots/AugmentedDF.lean) | 15 | (9.2.11), (9.4.4)–(9.4.5), (9.4.10)–(9.4.22) algebra, RQs 9.4.1–9.4.3, 9.4.5 (pp. 566, 585–601) |
| [`ADFRegression`](HAYUnitRoots/ADFRegression.lean) | 4 | OLS of the augmented autoregression under the null, (9.4.8)–(9.4.13), (9.4.23) (pp. 586–591) |
| [`ADFLimit`](HAYUnitRoots/ADFLimit.lean) | 10 | The generic ADF limit theorem `adf_limit`, measurability, stochastic-order bookkeeping (pp. 587–591) |
| [`ADFTools`](HAYUnitRoots/ADFTools.lean) | 10 | Ergodic LLN for functions of i.i.d. innovations, mean zero, (9.4.2), (9.4.18) for general `p` (pp. 586–589) |
| [`ADFLinear`](HAYUnitRoots/ADFLinear.lean) | 22 | The ADF design, AE 4, the stationary blocks, Proposition 9.6, ARIMA(1,1,0) instance (pp. 585–591, 609) |
| [`ADFDeterministic`](HAYUnitRoots/ADFDeterministic.lean) | 5 | Frisch–Waugh for the augmented autoregression with deterministic regressors (pp. 595–597, 610) |
| [`ADFIntercept`](HAYUnitRoots/ADFIntercept.lean) | 20 | Demeaning, AE 5, Proposition 9.7 (pp. 595–596, 610) |
| [`ADFExercises`](HAYUnitRoots/ADFExercises.lean) | 9 | RQs 9.3.5(b), 9.4.4, (9.4.19), Example 9.2, AE 6(b) `Z_t`, the trend regression's `(3,3)` element (pp. 582–611) |

## Build and verify

```bash
lake build
python3 scripts/verify.py
```

`scripts/verify.py` builds the library, elaborates the sources afresh, rejects `sorry`, `admit`,
new axioms and the other forbidden constructs, and audits the axioms of every declaration
(only `propext`, `Classical.choice` and `Quot.sound` are allowed). The log of the last run is in
[`verification/log.txt`](verification/log.txt).
