# Hansen Chapter 7: Asymptotic Theory for Least Squares, in Lean

This is the `Hansen/AsymptoticLeastSquares` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 7 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), cited by the
manuscript's printed pages (pp. 162–195). Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 7 develops the large-sample theory of least squares for the linear projection model
under random sampling: consistency (Theorem 7.1) and asymptotic normality (Theorems 7.2–7.3) of
`β̂`, consistency of the variance and covariance estimators (homoskedastic, HC0–HC3, Theorems
7.4–7.7), the delta method for `θ = r(β)` (Theorems 7.8–7.10), t-statistics, confidence intervals,
Wald statistics and confidence regions (Theorems 7.11–7.14), and the uniform bounds on residuals
and leverage (Theorems 7.16–7.17). Following the programme's decision 1, Hansen's i.i.d. setting is
reduced to Hayashi's ergodic stationary one: Assumption 7.1 implies Hayashi's Assumptions 2.1–2.4
for the projection coefficient, and `Xᵢeᵢ` is an i.i.d. mean-zero (hence martingale difference)
sequence, so consistency, asymptotic normality, `σ̂²` and HC0 are corollaries of Hayashi
Chapter 2 and of the Foundations F1, F3, F4 and F5; what does not reduce (the leverage-weighted
estimators, the uniform bounds, the book's proof of (7.20), Assumption 7.4 in place of a
nonsingular `Ω`, the coverage limits) is proved here. A heteroskedastic Gaussian design and
Hayashi's homoskedastic design show that the assumption bundles are satisfiable. The Edgeworth
expansion (Theorem 7.15) is deferred (proposal decision 6). Five printed errors are recorded in
[corrections](docs/corrections.md): the `V_β` of the heteroskedastic example (with Lean
counterexamples), the interchanged HC2/HC3 weights, the Cramér condition of Theorem 7.15 (which
can never hold as printed), the coverage of `c = 1.96`, and a missing rank condition in
Exercise 7.27 (with a counterexample). The library contains **190 theorems**.

* **Setup and designs** (§§7.1, 7.3): the projection coefficient (`projCoef`), Assumptions
  7.1–7.2 (`Assumption71`, `Assumption72`), the reduction to Hayashi (`setup_olsAssumptions`,
  `setup_mds`, `setup_assumption26`), the designs `insth_assumption72` and `insto_assumption72`.
* **Consistency** (§7.2): (7.1)–(7.4) and Theorem 7.1 (`eq_7_1`, `eq_7_2`, `eq_7_3`, `eq_7_4`,
  `theorem_7_1`).
* **Asymptotic normality** (§7.3): Theorems 7.2–7.3 (`theorem_7_2`, `theorem_7_3`), (7.5),
  (7.9), (7.11) (`eq_7_5`, `eq_7_9`, `eq_7_11`), `β̂ = β + O_p(n^{−1/2})` (`normal_isOp`).
* **Joint distribution** (§7.4): the two-regressor case (`jd_homo_two`), the corrected
  heteroskedastic example (`jd_example_vbeta`, `jd_example_printed_false`), (7.13)–(7.16)
  (`exercise_7_5`, `eq_7_14`–`eq_7_16`).
* **Variance and covariance estimation** (§§7.5–7.9): (7.17)–(7.23) and Theorems 7.4–7.7
  (`eq_7_17`, `eq_7_18`, `theorem_7_4`, `theorem_7_5`, `eq_7_20`–`eq_7_23`, `theorem_7_6`,
  `theorem_7_7`), HC0–HC3 as `n` times Chapter 4's estimators (`vest_vHC0_eq`, `ahc_vHC1_eq`,
  `ahc_vHC2_eq`, `ahc_vHC3_eq`).
* **Functions of parameters** (§7.10): Assumption 7.3, Theorems 7.8–7.10 (`Assumption73`,
  `theorem_7_8`, `theorem_7_9`, `theorem_7_10`), (7.26), (7.29) (`eq_7_26`, `func_ratio_vtheta`,
  `eq_7_29`).
* **Inference** (§§7.11–7.18): Theorems 7.11–7.14 (`theorem_7_11`, `theorem_7_12`,
  `theorem_7_13`, `theorem_7_14`), (7.34), (7.36) (`eq_7_34`, `eq_7_36`), `W = T²`
  (`inf_wald_eq_tsq`), confidence regions (`inf_region_coverage`), Assumption 7.4 satisfiable
  (`insth_assumption74`, `insto_homoskedastic`).
* **Edgeworth expansion** (§7.19): the printed Cramér condition refuted
  (`edge_cramer_printed_false`) and the two-sided cancellation (`edge_two_sided`).
* **Residuals and leverage** (§§7.20–7.21): (7.39)–(7.42), Theorems 7.16–7.17 and (7.24)
  (`eq_7_39`, `eq_7_40`, `theorem_7_16`, `eq_7_42`, `theorem_7_17`, `eq_7_24`).
* **Exercises** (§7.22): the analytic content of Exercises 7.1–7.9, 7.11–7.17, 7.19, 7.20,
  7.22–7.25 and 7.27 (`exercise_7_1` … `exercise_7_27`); Exercise 7.19 (`exercise_7_19`,
  least squares on the two halves of a split sample, `√n(β̂₁ − β̂₂) →d N(0, 2V_β)`) uses F4's
  joint convergence of independent sequences (`indjoint_sub_gaussian`).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| `HANAsymptoticLeastSquares/Setup.lean` | 15 | Assumptions 7.1–7.2, the projection coefficient, reduction to Hayashi Ch 2 |
| `HANAsymptoticLeastSquares/Instance.lean` | 18 | heteroskedastic Gaussian and homoskedastic designs |
| `HANAsymptoticLeastSquares/Consistency.lean` | 7 | §7.2: (7.1)–(7.4), Theorem 7.1 |
| `HANAsymptoticLeastSquares/Normality.lean` | 10 | §7.3: Theorems 7.2–7.3, (7.5), (7.9)–(7.11) |
| `HANAsymptoticLeastSquares/JointDistribution.lean` | 18 | §7.4, Exercises 7.4–7.5, (7.13)–(7.16) |
| `HANAsymptoticLeastSquares/VarianceEstimation.lean` | 15 | §§7.5–7.8: Theorems 7.4–7.6, (7.17)–(7.23) |
| `HANAsymptoticLeastSquares/Leverage.lean` | 15 | §§7.20–7.21: Theorems 7.16–7.17, (7.24), (7.39)–(7.42) |
| `HANAsymptoticLeastSquares/AlternativeHC.lean` | 10 | §7.9: HC1–HC3, Theorem 7.7 |
| `HANAsymptoticLeastSquares/Functions.lean` | 9 | §7.10: Assumption 7.3, Theorems 7.8–7.10, (7.26)–(7.29) |
| `HANAsymptoticLeastSquares/Inference.lean` | 20 | §§7.11–7.18: Theorems 7.11–7.14, (7.33)–(7.38), confidence regions |
| `HANAsymptoticLeastSquares/Edgeworth.lean` | 3 | §7.19: the Cramér condition, coverage algebra |
| `HANAsymptoticLeastSquares/Exercises.lean` | 9 | Exercises 7.1–7.3, 7.6–7.7 |
| `HANAsymptoticLeastSquares/ExercisesB.lean` | 15 | Exercises 7.8–7.9, 7.11–7.14, 7.16–7.17, 7.23 |
| `HANAsymptoticLeastSquares/ExercisesC.lean` | 14 | Exercises 7.15, 7.20, 7.22, 7.24–7.25, 7.27 |
| `HANAsymptoticLeastSquares/SplitSample.lean` | 12 | Exercise 7.19: independent half-samples, `√n(β̂₁ − β̂₂) →d N(0, 2V_β)` |

## Build and verify

```sh
lake build
python3 scripts/verify.py
```

`scripts/verify.py` builds the library, elaborates all sources freshly in one file, and audits that
every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.
