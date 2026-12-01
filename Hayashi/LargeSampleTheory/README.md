# Hayashi Chapter 2: Large-Sample Theory, in Lean

This is the `Hayashi/LargeSampleTheory` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 2 of Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), pp. 88–185, cited
by the book's printed pages; every formula was read from the page images. Run the commands below
from this directory. [Return to the library index](../../README.md).

The general limit theory of §2.1, the time-series concepts of §2.2 and the Lindeberg–Feller parts
of Appendix 2.A and §2.12 are proved in the shared layers F4 (`EMFAsymptotics`) and F5
(`EMFErgodicStationary`); the [source map](docs/source-map.md) points every such item there.
This project proves the chapter's own results for OLS with ergodic stationary data: consistency
and asymptotic normality of `b` (Proposition 2.1), consistency of `s²` (Proposition 2.2) and of
White's `Ŝ` for any number of regressors (Proposition 2.4), the robust `t`, Wald and nonlinear
Wald statistics (Proposition 2.3), asymptotic power and the noncentral `χ²` limit under local
alternatives, the consequences of conditional homoskedasticity, including the identity of the
robust and Chapter 1 statistics and the asymptotic laws of Chapter 1's `t` and `F`
(Proposition 2.5, Analytical Exercise 5, `nR²` in Review Question 2.6.5), weighted least squares (Analytical Exercises 6–7), the
least squares projection (Propositions 2.7–2.8), Example 2.4, the serial correlation tests
(Proposition 2.9 for any number of lags, with known or estimated mean, Box–Pierce and Ljung–Box;
Proposition 2.10 and Appendix 2.B with the modified `Q`, for regressions with predetermined
regressors), the efficient market hypothesis of §2.11, the time regression (Proposition 2.11 and
its `t`-values), and the MA(2) exercise. Every assumption bundle has a proved instance (i.i.d.
Gaussian data). Printed errors are corrected with Lean counterexamples (Analytical Exercise
10(c) for `n = 1`; (2.10.20) needs `Iₚ − Φ` nonsingular, which fails when a lagged error is a
regressor). White's Proposition 2.6, Analytical Exercises 11–12 and the WLS results with
estimated `α` are not formalised; the [source map](docs/source-map.md) gives each reason and the
[corrections](docs/corrections.md) list every departure. The project depends on F1, F3, F4, F5,
Hayashi Chapter 1 (`HAYFiniteSampleOLS`) and Ljungqvist–Sargent's `LSLinearProjections`. The
library contains **307 theorems**.

* **Setup** (§2.3): the data `(yᵢ, xᵢ)`, `εᵢ`, `gᵢ`, `S_xx`, `s_xy`, `b`, `ḡ`, `Σ_xx`, `S`,
  `Avar(b)` (`olsErr`, `olsG`, `sxx`, `sxy`, `olsB`, `gbar`, `sigmaXX`, `smat`, `avar`), the
  sampling error (`setup_b_sub_beta`, `eq_2_3_7`), Assumptions 2.1–2.7 (`OLSAssumptions`,
  `Assumption25`, `Assumption26`, `Assumption27`), plims of products, determinants and inverses
  (`setup_plim_mulVecE`, `setup_plim_det`, `setup_prob_det_eq_zero`), `S_xx →p Σ_xx`, `ḡ →p 0`.
* **Instance**: the Gaussian location model satisfies Assumptions 2.1–2.7 (`inst_assumptions`);
  i.i.d. mean-zero vectors are an m.d.s. (`inst_mdsVec_of_iid`).
* **OLS asymptotics** (§2.3): `prop_2_1_a`, `prop_2_1_b`, `ols_asymp_normal`, `prop_2_1_c`,
  (2.3.9)–(2.3.11) (`eq_2_3_9`, `eq_2_3_10`, `ols_resid_sq_mean`), `ols_review_2_3_5`, `prop_2_2`.
* **Testing** (§2.4): `prop_2_3_a`, `prop_2_3_b`, `prop_2_3_c`, `eq_2_4_7`, consistency of the
  `t`-test (`test_t_consistent`), local alternatives (`eq_2_4_4`), Review Questions 2.4.1–2.4.3.
* **Estimating `S`** (§2.5): `prop_2_4`, `estS_entry`, `eq_2_5_4`, `eq_2_5_1'`.
* **Conditional homoskedasticity** (§2.6): `example_2_6`, the Chapter 1 bridge (`dataX`,
  `homo_olsCoef_eq`, `eq_2_6_2`, `eq_2_6_3`, `homo_wald_eq_F`), `eq_2_6_4`, `eq_2_6_5`,
  `prop_2_5_a`, `prop_2_5_b`, `prop_2_5_c_t`, `prop_2_5_c_F`, `homo_review_2_6_1`.
* **White's test** (§2.7): `eq_2_7_1`, `eq_2_7_2`, `example_2_7`, `review_2_7_1`.
* **Projection** (§2.9): `prop_2_7`, `prop_2_8`, `eq_2_9_6`, `proj_ols_consistent`,
  `exercise_2_8`, `review_2_9_1`, `review_2_9_3`.
* **Example 2.4** (§2.2): `cos(iw)` is white noise (`example_2_4_whiteNoise`) and not strictly
  stationary (`example_2_4_not_stationary`); Review Questions 2.2.2 and 2.9.2 (`review_2_2_2`,
  `review_2_9_2`, `review_2_9_2_example`).
* **Serial correlation** (§2.10): `SerialHyp` (no fourth moment, `serial_integral_mul_condExp`)
  and `serial_instance`, `exercise_2_9_a`–`exercise_2_9_d`, Box–Pierce and Ljung–Box for one lag
  (`eq_2_10_4`, `eq_2_10_5`), `review_2_10_2`, `review_2_10_3`.
* **Proposition 2.9 for `p` lags** (§2.10): `prop_2_9_gamma`, `prop_2_9_rho`, `eq_2_10_4_p`,
  `eq_2_10_5_p`.
* **Proposition 2.10** (§2.10, Appendix 2.B): `ModQHyp` and `modq_instance`, the stacked m.d.s.
  and (2.B.2) (`modq_mds`, `modq_cov`), (2.10.10) (`modq_resid_prod`), `prop_2_10_gamma`,
  `prop_2_10_rho`, `eq_2_10_19`, `eq_2_10_20`, the singular case (`modq_phi_singular`,
  `modq_phi_singular_instance`), Proposition 2.9 with the sample mean (`prop_2_9_rho_mean`,
  `eq_2_10_4_mean`).
* **WLS** (§2.8): Analytical Exercise 6 (`exercise_2_6_a`–`exercise_2_6_d`, `exercise_2_6`).
* **Rational expectations** (§2.11): `eq_2_11_1`–`eq_2_11_3`, `remh_eta_mds`,
  `remh_implication_1`, `eq_2_11_6`, `eq_2_11_7`, `review_2_11_2`.
* **Time regressions** (§2.12): `eq_2_12_7`, `prop_2_11`, `time_t_eq`, `time_t_clt`,
  `time_review_2_12_1`, `time_review_2_12_2`.
* **Exercises and Review Questions**: `exercise_2_3`, `exercise_2_5_identity`,
  `exercise_2_5_event`, `exercise_2_5`, `exercise_2_7`, `exercise_2_7_S`, `exercise_2_10_a`,
  `exercise_2_10_c`, `exercise_2_10_c_printed_false`, `exercise_2_10_d`, `review_2_1_5`,
  `review_2_2_4_mds`, `review_2_2_4_not_stationary`, `review_2_3_1`, `review_2_3_2_b`,
  `review_2_3_3`, `review_2_6_2`, `review_2_6_5`, `review_2_8_1`, `review_2_9_4_a`, `review_2_9_4_b`,
  `review_2_12_2_t`; derivations (2.3.2)–(2.3.3) (`eq_2_3_2`, `eq_2_3_3`), (2.4.6) (`eq_2_4_6`)
  and the noncentral Wald limit (`eq_2_4_wald_local`).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [`Setup`](HAYLargeSampleTheory/Setup.lean) | 32 | Data, estimators, Assumptions 2.1–2.7, sampling error, plim lemmas (§2.3, pp. 109–113) |
| [`Instance`](HAYLargeSampleTheory/Instance.lean) | 9 | Gaussian model satisfying Assumptions 2.1–2.7; i.i.d. vectors are an m.d.s. |
| [`OLSAsymptotics`](HAYLargeSampleTheory/OLSAsymptotics.lean) | 16 | Propositions 2.1–2.2, (2.3.9)–(2.3.11), RQ 2.3.5 (pp. 113–117) |
| [`Testing`](HAYLargeSampleTheory/Testing.lean) | 16 | Proposition 2.3, test consistency, local alternatives, RQs 2.4.1–2.4.3 (pp. 117–123) |
| [`EstimatingS`](HAYLargeSampleTheory/EstimatingS.lean) | 6 | Proposition 2.4, (2.5.1)–(2.5.4), (2.5.1′), Anal. Ex. 4 (pp. 123–125) |
| [`Homoskedasticity`](HAYLargeSampleTheory/Homoskedasticity.lean) | 24 | Example 2.6, (2.6.2)–(2.6.5), Proposition 2.5, Chapter 1 bridge, RQ 2.6.1 (pp. 126–130) |
| [`WhiteTest`](HAYLargeSampleTheory/WhiteTest.lean) | 4 | (2.7.1)–(2.7.2), Example 2.7, RQ 2.7.1 (pp. 131–133) |
| [`Projection`](HAYLargeSampleTheory/Projection.lean) | 8 | Propositions 2.7–2.8, (2.9.5)–(2.9.7), Anal. Ex. 8, RQs 2.9.1, 2.9.3 (pp. 137–141) |
| [`Example24`](HAYLargeSampleTheory/Example24.lean) | 15 | Example 2.4, RQs 2.2.2, 2.9.2 (pp. 101, 108, 141) |
| [`SerialCorrelation`](HAYLargeSampleTheory/SerialCorrelation.lean) | 20 | Anal. Ex. 9, Proposition 2.9 (`p = 1`), Box–Pierce, Ljung–Box, RQs 2.10.2–2.10.3 (pp. 141–149) |
| [`SerialVector`](HAYLargeSampleTheory/SerialVector.lean) | 14 | Proposition 2.9 for `p` lags, (2.10.3)–(2.10.5) (pp. 142–144) |
| [`ModifiedQ`](HAYLargeSampleTheory/ModifiedQ.lean) | 58 | Proposition 2.10, (2.10.6)–(2.10.20), App. 2.B, Proposition 2.9 with `z̄ₙ` (pp. 144–147, 165–168) |
| [`WLS`](HAYLargeSampleTheory/WLS.lean) | 9 | §2.8, Anal. Ex. 6 (pp. 133–137, 169–170) |
| [`RationalExpectations`](HAYLargeSampleTheory/RationalExpectations.lean) | 8 | (2.11.1)–(2.11.7), Implications 1–2, RQ 2.11.2 (pp. 150–160) |
| [`TimeRegressions`](HAYLargeSampleTheory/TimeRegressions.lean) | 22 | (2.12.1)–(2.12.15), Proposition 2.11, RQs 2.12.1–2.12.2 (pp. 160–164) |
| [`Exercises`](HAYLargeSampleTheory/Exercises.lean) | 4 | Anal. Ex. 3, 10(c) corrected and refuted for `n = 1` (pp. 168–173) |
| [`ExercisesB`](HAYLargeSampleTheory/ExercisesB.lean) | 21 | Anal. Ex. 5, 7, 10(a), 10(d) (pp. 169–173) |
| [`ReviewQuestions`](HAYLargeSampleTheory/ReviewQuestions.lean) | 8 | RQs 2.1.5, 2.2.4, 2.3.1, 2.3.2(b), 2.3.3, 2.6.2, 2.8.1 |
| [`ReviewQuestionsB`](HAYLargeSampleTheory/ReviewQuestionsB.lean) | 13 | (2.3.1)–(2.3.3), (2.4.6), noncentral Wald, RQs 2.6.5, 2.9.4, 2.12.2 |

## Build and verify

```bash
lake build
python3 scripts/verify.py > verification/log.txt 2>&1
tail -1 verification/log.txt
```

`verify.py` builds the library, elaborates all sources afresh with the standard linter set, and
audits every declaration's axioms (only `propext`, `Classical.choice` and `Quot.sound` are
allowed).
