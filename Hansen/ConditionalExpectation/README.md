# Hansen Chapter 2: Conditional Expectation and Projection, in Lean

This is the `Hansen/ConditionalExpectation` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 2 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), cited by the
manuscript's printed pages (pp. 12–60). Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 2 is the population theory of regression. The conditional expectation function is
formalised in full measure-theoretic generality: `E[Y | X]` is Mathlib's conditional expectation
given `σ(X)` for a random vector in any measurable space, and the CEF `m` with `m(X) = E[Y | X]`
comes from the Doob–Dynkin factorisation, so the text's density formulas are special cases. The
chapter's Theorems 2.1–2.14 are proved: the laws of iterated expectations, the conditioning
theorem, the CEF error, variance monotonicity, best prediction, the law of total variance, the
best linear predictor under Assumption 2.1 (Theorem 2.9, all six parts), the intercept form
(Theorem 2.10, a corollary of Ljungqvist–Sargent's Theorem B.1.1), the partitioned projection via
F1's partitioned inverse, the coefficient decomposition, omitted-variable bias, best linear
approximation, regression to the mean, reverse regression, random coefficients (Theorem 2.11),
potential outcomes with the conditional independence assumption (Theorem 2.12, through Mathlib's
conditional independence and regular conditional distributions), existence of the conditional
expectation (Theorem 2.13), identification (Theorem 2.14) and censoring. Assumption 2.1 is shown
satisfiable by a jointly Gaussian `(Y, X)`, and a non-Gaussian example with a nonlinear CEF
witnesses `CEF ≠ best linear predictor`. All 22 exercises are formalised except Exercise 2.20's
density computation. Fourteen printed errors are recorded in [corrections](docs/corrections.md),
with Lean counterexamples to the `log(1 + x) ≃ x` accuracy claims, the integrability hypothesis
of Theorem 2.3 and the censored distribution function at `u = τ`. The project depends on F1
(`EMFMatrixAlgebra`) and on Ljungqvist–Sargent's `LinearProjections`. The library contains
**204 theorems**.

* **The CEF** (§§2.5–2.13): `cef`, `cefFn`, `cefErr`; Theorems 2.1–2.8 (`theorem_2_1` …
  `theorem_2_8`, with σ-algebra versions `theorem_2_2_sigma`, `theorem_2_6_sigma`,
  `theorem_2_7_sigma`), Definitions 2.1–2.4 (`cvar`, `def_2_2`, `IsHomoskedastic`,
  `IsHeteroskedastic`), the rescaled error (`eq_2_11`), regression derivatives and dummy
  variables (`eq_2_14_deriv_one`, `linear_cef_deriv`, `dummy_two`, `dummy_categorical_sigma`).
* **Logs and percentages** (§2.4): (2.2)–(2.3) and the corrected accuracy claims
  (`log_approx_printed_false`, `log_approx_corrected`, `pct_approx_corrected`).
* **Best linear predictor** (§§2.18–2.21): `Assumption21`, (2.19) (`eq_2_19`), the box results
  (`qXX_posDef_iff`, `eq_2_29_not_identified`, `minimization_box`, `minimization_box_foc`),
  Theorem 2.9 (`theorem_2_9_1` … `theorem_2_9_6`), (2.36) (`eq_2_36`) and Theorem 2.10
  (`theorem_2_10`).
* **Sub-vectors and omitted variables** (§§2.22–2.25): (2.43) (`eq_2_43`, `eq_2_43_beta`),
  `coef_decomposition`, `ovb_short_long`, `ovb_iff`, `ovb_three_short`, `ovb_three_medium`, and
  the best linear approximation (`eq_2_46_48`).
* **Applications** (§§2.26–2.30): regression to the mean (`regression_to_mean_abs`,
  `regression_to_mean_eq_one`, `regression_var_lt_iff`), reverse regression, Theorem 2.11
  (`theorem_2_11_mean`, `theorem_2_11_var`), causal effects (`ace_of_indep`, `theorem_2_12`) and the
  Jennifer–George example (`jg_regression_vs_ace`, `jg_conditional_ace`, `jg_table_2_4`).
* **Identification** (§§2.31–2.32): Theorems 2.13–2.14 (`theorem_2_13_exists`,
  `theorem_2_13_unique`, `theorem_2_14`), Definition 2.10 (`IsIdentifiedOn`) and censoring
  (`censored_cdf`, `censored_mean_not_identified`, `censored_quantile_identified`).
* **Instances and counterexamples**: standard normal moments, `assumption21_gaussian`,
  `gaussian_cef_eq_blp`, the §2.28 example (`nonlinear_cef_ne_blp`), `mean_indep_not_indep`,
  `heteroskedastic_instance`, `homoskedastic_instance`, `theorem_2_3_printed_false`,
  `regression_fallacy`, `ovb_cannot_rank`.
* **Exercises 2.1–2.22**: `exercise_2_1` … `exercise_2_22` (Exercise 2.20 not formalised).

All names are in the namespace `Hansen.ConditionalExpectation`. The [source map](docs/source-map.md)
locates every item of the chapter.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [CEF](HANConditionalExpectation/CEF.lean) | 43 | the CEF, Theorems 2.1–2.8, Definitions 2.1–2.4, (2.11), §§2.14–2.17 (pp. 17–33) |
| [LogsPercentages](HANConditionalExpectation/LogsPercentages.lean) | 9 | §2.4, (2.2)–(2.3), corrected accuracy claims (pp. 16–17) |
| [Identification](HANConditionalExpectation/Identification.lean) | 9 | Theorems 2.13–2.14, Definition 2.10, censoring (pp. 54–56) |
| [LinearProjection](HANConditionalExpectation/LinearProjection.lean) | 25 | Assumption 2.1, Theorems 2.9–2.10, (2.17)–(2.40) (pp. 34–41) |
| [Partitioned](HANConditionalExpectation/Partitioned.lean) | 25 | (2.41)–(2.48): sub-vectors, coefficient decomposition, omitted variables, best approximation (pp. 41–44) |
| [Applications](HANConditionalExpectation/Applications.lean) | 20 | §§2.26–2.30: regression to the mean, reverse regression, Theorems 2.11–2.12, Jennifer–George (pp. 45–54) |
| [Examples](HANConditionalExpectation/Examples.lean) | 33 | Gaussian instances of Assumption 2.1, §2.28, §2.8, counterexamples |
| [Exercises](HANConditionalExpectation/Exercises.lean) | 40 | Exercises 2.1–2.22 (pp. 58–60) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
