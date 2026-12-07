# Hayashi Chapter 1: Finite-Sample Properties of OLS, in Lean

This is the `Hayashi/FiniteSampleOLS` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 1 of Fumio Hayashi, *Econometrics* (Princeton University Press, 2000), pp. 3–87, cited by
the book's printed pages; every formula was read from the page images. Run the commands below
from this directory. [Return to the library index](../../README.md).

The chapter develops the classical linear regression model conditional on the regressors: the
algebra of least squares, the finite-sample moments of OLS (Gauss–Markov, unbiasedness of `s²`),
exact `t` and `F` tests under normality, the relation to maximum likelihood with the Cramér–Rao
bound, and generalized least squares, applied to Nerlove's cost function. All of it is formalised,
with the conditioning on `X` made precise: each result is proved for a fixed `X` of full column
rank and a random error, and the unconditional versions follow by the law of total expectation
(Mathlib's conditional expectation). The algebra (normal equations, projections, `R²`, leverage
and the leave-one-out formula, Frisch–Waugh–Lovell, restricted least squares, the Wald and `SSR`
forms of `F`, GLS) is stated for arbitrary finite index sets so that Hansen's Chapters 3–5 and 8–9
can import it. The Cramér–Rao inequality, which Hayashi states without proof, is proved under
explicit regularity conditions, with a model in which they hold and the bound is attained, and
Proposition 1.6 (`b` is best unbiased) is proved for regular unbiased estimators. Analytical
Exercise 7(b) is false as printed for nonlinear unbiased estimators and is corrected, with a Lean
counterexample; footnote 16 is refuted in F3; four statements need an added condition (the
leave-one-out formula, Proposition 1.5, the confidence interval's endpoints and the `R²`
identities), all recorded in [corrections](docs/corrections.md). Empirical results, figures and
the remark citing Rao on unbiased estimators of `σ²` are not formalised (see the
[source map](docs/source-map.md)). The project depends on F1 `MatrixAlgebra` and F3
`SamplingDistributions`. The library contains **242 theorems**.

* **Algebra of least squares** (§1.2): `SSR` and its gradient (`eq_1_2_2`, `eq_1_2_3_grad`), the
  add-and-subtract identity and unique minimisation (`alg_ssr_add_subtract`, `eq_1_2_1`,
  `alg_ols_unique_min`), normal equations (`eq_1_2_3`, `eq_1_2_3'`), `b = S_xx⁻¹s_xy`
  (`eq_1_2_5'`), `SSR = ε'Mε` and the sampling error (`eq_1_2_12`, `eq_1_2_14`), `R²_uc` and `R²`
  (`eq_1_2_15`–`eq_1_2_17`, `alg_rsq_bounds`, `alg_rsq_neg_example`, `alg_rsq_le_rsqUc`), leverage
  and the leave-one-out formula (`eq_1_2_19`–`eq_1_2_21`), invariance to units
  (`alg_ols_mul_right`, `alg_rsq_units`).
* **Partitioned regression** (Exercises 2–4): the centring annihilator (`fwl_centering_props`),
  Frisch–Waugh–Lovell (`fwl`, `fwl_coef_y`, `fwl_ssr_diff`, `fwl_ssr_tilde_on_X`), the
  deviation-from-the-mean regression (`fwl_demeaned`) and the counterexample of 4(d), 4(f)(iv)
  (`fwl_counterexample`).
* **Restricted least squares and `F`** (§1.4, Exercises 5–6): `R(X'X)⁻¹R' > 0` (`review_1_4_3`),
  the restricted estimator, its first-order conditions and minimality (`rls_foc`, `rls_min`,
  `rls_eq_of_min`), `SSR_R − SSR_U` (`rls_ssr_diff`), (1.4.9) = (1.4.11) (`eq_1_4_9_eq_1_4_11`),
  `F = t²` (`rls_F_eq_t_sq`), `R²` as an `F` ratio (`rls_F_rsq`), substitution
  (`rls_eq_substitution`).
* **Finite-sample moments and GLS** (§§1.3, 1.6): `ErrorMoments` with its Gaussian instance
  (`moments_gaussian`); Propositions 1.1–1.2 (`prop_1_1_a`–`prop_1_1_d`, `prop_1_2`), the
  Gauss–Markov matrix inequality (`moments_gm_matrix`); GLS (`eq_1_6_2`, `eq_1_6_5`,
  `gls_transformed_errors`), Proposition 1.7 (`prop_1_7_a`–`prop_1_7_c`), WLS (`gls_wls`),
  Review Questions 1.6.1–1.6.4; Exercise 7 (`gls_cov_linear_zero`, `gls_hint_variance_reduction`,
  `gls_ex7b_printed_false`, `gls_ex7c`).
* **Normal theory** (§1.4): (1.4.2)–(1.4.3) (`eq_1_4_2`, `eq_1_4_3`), Propositions 1.3–1.4
  (`prop_1_3`, `prop_1_4`), test sizes, confidence interval and `p`-values (`normal_t_size`,
  `eq_1_4_6`, `normal_pvalue_iff`, `eq_1_4_7`, `normal_F_size`, `normal_pvalueF_iff`), Review
  Questions 1.4.4, 1.4.5, 1.4.7.
* **Maximum likelihood** (§1.5): the log likelihood and Proposition 1.5 (`logLik`, `prop_1_5`,
  `eq_1_5_6`–`eq_1_5_8`), score and Hessian (`eq_1_5_13a`–`eq_1_5_14c`), the `F` test as a
  likelihood ratio test (`eq_1_5_17`, `eq_1_5_19`, `ml_F_strictMono`).
* **Cramér–Rao** (§1.5): `cramer_rao_cov`, `cramer_rao` and its instance (`cr_instance_apply`),
  the score has mean zero (`review_1_5_1`), the information matrix and its equality
  (`eq_1_5_15`, `review_1_5_4`, `eq_1_5_16`), Proposition 1.6 (`prop_1_6`, `cr_ols_regular`),
  the bound for `σ²` and `s²` (`cr_sigma2_bound`, `cr_s2_not_attained`).
* **Conditioning on `X`** (§§1.1, 1.3): (1.1.8)–(1.1.11), (1.3.2), Review Questions 1.1.3,
  1.1.6, 1.3.4 (`eq_1_1_8`, `eq_1_1_9`, `cond_unbiased`, `eq_1_3_2`, `review_1_3_4_b`).
* **Random samples** (§1.1, pp. 12–14): (1.1.15)–(1.1.17) (`eq_1_1_15`, `eq_1_1_16_17`), Review
  Question 1.1.2 `E(εᵢεⱼ | X) = E(εᵢ | xᵢ)E(εⱼ | xⱼ)` (`review_1_1_2`) and Review Question 1.1.4,
  a normal random sample satisfies Assumptions 1.1, 1.2 and 1.4 (`review_1_1_4`), from F3's
  conditional independence lemma and Gaussian conditioning.
* **Nerlove's cost function** (§1.7): Cobb–Douglas duality (`cost_min_le`, `cost_min_attained`,
  `eq_1_7_2`), homogeneity (`eq_1_7_5_homog`, `cost_homog_iff`), (1.7.6) and the numeraire
  (`eq_1_7_6`, `review_1_7_5`), (1.7.4′) (`eq_1_7_4'`), the printed statistics
  (`cost_printed_values`).
* **Exercises and Review Questions**: Analytical Exercises 1–7 (`exercise_1_1` …
  `exercise_1_7_c`) and the Review Questions with provable content (`review_1_s_q`).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| `HAYFiniteSampleOLS/Algebra.lean` | 44 | §1.2: `SSR`, normal equations, `P`, `M`, `R²`, leverage, leave-one-out, invariance |
| `HAYFiniteSampleOLS/Partitioned.lean` | 15 | Exercises 2–4: centring, Frisch–Waugh–Lovell, deviations from means |
| `HAYFiniteSampleOLS/Restricted.lean` | 17 | (1.4.8)–(1.4.11), Exercises 5–6: restricted least squares, `F` forms, `F = t²` |
| `HAYFiniteSampleOLS/Moments.lean` | 38 | §§1.3, 1.6: Propositions 1.1, 1.2, 1.7, GLS, WLS, Exercise 7 |
| `HAYFiniteSampleOLS/NormalTheory.lean` | 20 | §1.4: Propositions 1.3–1.4, sizes, confidence intervals, `p`-values |
| `HAYFiniteSampleOLS/MaximumLikelihood.lean` | 17 | §1.5: Proposition 1.5, score, Hessian, likelihood ratio |
| `HAYFiniteSampleOLS/CramerRao.lean` | 23 | §1.5: Cramér–Rao, information matrix, Proposition 1.6 |
| `HAYFiniteSampleOLS/Conditioning.lean` | 11 | §§1.1, 1.3: unconditional versions via conditional expectation |
| `HAYFiniteSampleOLS/CostFunction.lean` | 14 | §1.7: Cobb–Douglas duality, (1.7.6), Review Questions 1.7.x |
| `HAYFiniteSampleOLS/Exercises.lean` | 21 | Analytical Exercises 1–7 |
| `HAYFiniteSampleOLS/ReviewQuestions.lean` | 18 | Review Questions not stated in the topic modules |
| `HAYFiniteSampleOLS/RandomSample.lean` | 4 | §1.1: random samples, (1.1.15)–(1.1.17), Review Questions 1.1.2, 1.1.4 |

## Build and verify

```bash
lake build
python3 scripts/verify.py > verification/log.txt 2>&1
tail -1 verification/log.txt
```

`verify.py` builds the library, elaborates all sources afresh with the standard linter set, and
audits every declaration's axioms (only `propext`, `Classical.choice` and `Quot.sound` are
allowed).
