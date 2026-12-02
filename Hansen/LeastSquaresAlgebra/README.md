# Hansen Chapter 3: The Algebra of Least Squares, in Lean

This is the `Hansen/LeastSquaresAlgebra` proof project in
[LeanEconomics/LeanEconometrics](https://github.com/LeanEconomics/LeanEconometrics). It covers
Chapter 3 of Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022), cited by the
manuscript's printed pages (pp. 61–97). Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 3 is deterministic linear algebra on an `n × k` data matrix, most of which Hayashi's
Chapter 1 project and the Foundations' projection API already prove in matrix form; this project
states Hansen's versions (sums over observations, Hansen's numbering) as corollaries of those
proofs and adds what they lack. The least squares estimator is identified with the linear
projection coefficient of the empirical distribution, so that Theorem 3.1 is also Chapter 2's
Theorem 2.9.2 applied to the sample. The chapter's Theorems 3.1–3.7 are proved, with the full-rank
hypothesis made explicit: the projection matrix (Theorem 3.3, corrected), partitioned regression
by the swap of blocks and by the partitioned inverse of §3.17 (Theorem 3.4), Frisch–Waugh–Lovell
(Theorem 3.5), leverage (Theorem 3.6, with a Cauchy–Schwarz proof of `hᵢᵢ ≥ 1/n`) and the
leave-one-out formulas (Theorem 3.7, corrected with `hᵢᵢ < 1`), together with (3.5)–(3.48), the
analysis of variance, `R²`, influence and the collinearity cases of §3.24. All 23 analytic
exercises are formalised, with the analytic content of Exercises 3.24–3.25. Five printed errors
are recorded in [corrections](docs/corrections.md), with Lean counterexamples to Theorem 3.3's
hypothesis `n ≥ k`, to "the eigenvalues of `P` are 1 and 0" when `k = n`, and to Theorem 3.7
when `hᵢᵢ = 1`; the printed Table 3.1 sums do not reproduce the intercept `0.698` of (3.12). The
project depends on F1 (`EMFMatrixAlgebra`), Hayashi Chapter 1 (`HAYFiniteSampleOLS`) and Hansen
Chapter 2 (`HANConditionalExpectation`). The library contains **117 theorems**.

* **Samples and moment estimators** (§§3.2–3.3): Assumption 3.1 (`Assumption31`) with an
  instance, the empirical distribution (`empMeasure`, `eq_3_5`), moment and plug-in estimators
  (`mom_momentEst_eq_integral`, `mom_variance_plugin`).
* **The least squares estimator** (§§3.4–3.7): (3.6) as Chapter 2's `S(β)` under the empirical
  distribution (`eq_3_6`), Definition 3.1 (`IsLSEstimator`), (3.7)–(3.10) (`eq_3_7`, `eq_3_8`,
  `eq_3_10`), the moment form `β̂ = Q̂_XX⁻¹Q̂_XY` (`eq_3_11_moment`), Theorem 3.1 (`theorem_3_1`,
  `mom_theorem_3_1_projection`), the printed Table 3.1 arithmetic (`mom_table_3_1_coef`).
* **Residuals and matrix notation** (§§3.8–3.10): (3.15)–(3.18) (`eq_3_15`, `eq_3_16`, `eq_3_17`,
  `res_intercept`, `eq_3_18`), Theorem 3.2 (`theorem_3_2`).
* **Projection and annihilator** (§§3.11–3.12): Theorem 3.3 corrected (`theorem_3_3`,
  `res_theorem_3_3_part4`, `theorem_3_3_printed_false_rank`, `theorem_3_3_part4_printed_false`),
  (3.21)–(3.24) (`eq_3_21` … `eq_3_24`), the case `X = 1ₙ` (`res_projMat_oneCol`,
  `res_annMat_oneCol`).
* **Error variance, ANOVA, projections** (§§3.13–3.15): `σ̃²`, `σ̂²`, (3.28) and
  `σ̃² − σ̂² = n⁻¹e'Pe ≥ 0` (`eq_3_28`, `res_sigmaTilde2_sub_sigmaHat2`), (3.29)–(3.30), the
  analysis of variance and `R²` (`res_anova`, `res_anova_centred`, `res_rsq_two_forms`), the
  closest-point property (`res_projection_closest`).
* **Partitioned regression** (§§3.16–3.18): (3.32), the concentration argument (3.34)
  (`eq_3_34`), Theorem 3.4 (`theorem_3_4`), the partitioned-inverse derivation (3.39)
  (`eq_3_39`), Frisch–Waugh–Lovell (`theorem_3_5`).
* **Leverage, leave-one-out, influence** (§§3.19–3.21): Theorem 3.6 (`theorem_3_6`), `h̄`
  (`lev_hBar_bounds`, `lev_balanced`, `lev_single_dummy`), (3.42) (`eq_3_42`), existence of
  `β̂₍₋ᵢ₎` iff `hᵢᵢ < 1` (`lev_loo_rank_iff`), Theorem 3.7 corrected (`theorem_3_7`,
  `theorem_3_7_printed_false`), (3.45)–(3.48) (`eq_3_45`, `eq_3_46`, `eq_3_48`), influence
  (`lev_fitted_sub_loo`, `lev_influence`).
* **Computation and collinearity** (§§3.23–3.24): (3.50) ≡ (3.51) (`eq_3_50_3_51`), singular
  `X'X` iff dependent regressors (`lev_collinear_iff`) and the cases of §3.24.
* **Exercises 3.1–3.25** (§3.26): `exercise_3_1` … `exercise_3_25`, including the recursive
  update (`exercise_3_14`), `R² = corr(Y, Ŷ)²` (`exercise_3_15`), `R₂² ≥ R₁²` with equality iff
  `β̂₂ = 0` (`exercise_3_16`), the leave-one-out variance (`exercise_3_20`) and the
  counterexample of Exercise 3.22 (`exercise_3_22_counterexample`).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Moments](HANLeastSquaresAlgebra/Moments.lean) | 24 | §§3.2–3.7: Assumption 3.1, empirical distribution, moment estimators, (3.6)–(3.11), Theorem 3.1, Table 3.1 (pp. 61–70) |
| [Residuals](HANLeastSquaresAlgebra/Residuals.lean) | 29 | §§3.8–3.15: residuals, (3.18), Theorems 3.2–3.3, (3.21)–(3.30), `R²`, projections (pp. 70–77) |
| [Partitioned](HANLeastSquaresAlgebra/Partitioned.lean) | 11 | §§3.16–3.18: (3.32)–(3.39), Theorems 3.4–3.5 (pp. 77–81) |
| [Leverage](HANLeastSquaresAlgebra/Leverage.lean) | 23 | §§3.19–3.24: Theorems 3.6–3.7, (3.40)–(3.51), influence, collinearity (pp. 81–89) |
| [Exercises](HANLeastSquaresAlgebra/Exercises.lean) | 30 | Exercises 3.1–3.25 (pp. 93–96) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
