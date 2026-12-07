# Corrections and departures: Hansen Chapter 29

Bruce E. Hansen, *Econometrics* (2022, manuscript pages), Chapter 29, Machine Learning,
pp. 922–957. Each item gives what the book says, what is true, and the Lean names (relative to
`Hansen.MachineLearning`). The items were checked against the text and the page images
(pp. 927, 928, 944, 945, 946, 950, 951). Item 2 was not in the survey; the survey's remark that
(29.30) also "drops squares" is not borne out by the page image (the squares are printed).

## Printed errors

1. **p. 928, Theorem 29.2: "if `0 < λ < 2σ̲²/β'β`, `mse[β̂_ridge | X] < mse[β̂_ols | X]`" with
   `σ̲² = minₓ σ²(x)`.** False under heteroskedasticity. With rows of `X` equal to `(0, 0)`,
   `(2, 3)`, `(−3, −2)`, `σ²(Xᵢ) = (1, 1, 100)` (so `σ̲² = 1`), `β = (2, −1)'`, `λ = 1/5 < 2/5`,
   the direction `v = (3, 4)'` gives `v'(mse_ols − mse_ridge)v = −89/25 < 0`:
   `theorem_29_2_printed_false` (with the non-vacuity instance `rmse_gaussian_instance`). The
   faulty step of the proof (p. 951) is
   `λ_min((X'X)⁻¹X'DX + X'DX(X'X)⁻¹) = 2 min α'(X'X)^{−1/2}X'DX(X'X)^{−1/2}α`: the symmetric
   part of a product of positive definite matrices need not have the eigenvalues of the similar
   symmetric matrix. The difference (29.28) is proved exactly (Hansen's `≥` drops the PSD term
   `λ²Q⁻¹SQ⁻¹`): `eq_29_28`. True under homoskedasticity `D = σ²I` (Theobald, 1974):
   `theorem_29_2` (`λ > 0`, `λβ'β < 2σ²`), via `rmse_theobald_posDef`.
2. **p. 927, the leave-one-out ridge estimator `(Σ_{j≠i}XⱼXⱼ' + Λ)⁻¹(Σ_{j≠i}XⱼYᵢ)`.** The
   second sum must be `Σ_{j≠i}XⱼYⱼ` (`ridgeLooCoef`). With the printed `Yᵢ`, Theorem 29.1 fails
   (`n = 2`, `p = 1`, `X = (1, 1)'`, `Y = (0, 1)'`, `Λ = 1`: printed error `0`, formula
   `−1/2`): `theorem_29_1_printed_false`.
3. **p. 951, proof of Theorem 29.3, (29.30): `Σ 2exp(−λ²/16nV_{nj}) ≤ 2p^{1 − C²/16σ̄²}`.** The
   Gaussian tail `2exp(−x²/2)` at `x = λ/(4(nV_{nj})^{1/2})` is `2exp(−λ²/(32nV_{nj}))`
   (`eq_29_30_printed_exponent`); the bound is `2p^{1 − C²/32σ̄²}` (`eq_29_29`, `eq_29_30`,
   `eq_29_30_power`). The conclusion of Theorem 29.3 is unaffected since `C` is taken large
   (`theorem_29_3`, `theorem_29_3_prob_small`). The appeal to "Jensen's inequality" there is not
   needed.
4. **p. 945, (29.20): "`(Q⁻¹ΩQ⁻¹)√n(β̂_Lasso−IV − β) →d N(0, I_k)`".** The normaliser must be
   `(Q⁻¹ΩQ⁻¹)^{−1/2}`. Scalar case: `V^{−1/2}√n(β̂ − β) →d N(0, 1)` (`eq_29_20`), whereas
   `V√n(β̂ − β) →d N(0, V³)`, which is `N(0, 1)` only when `V = 1`
   (`eq_29_20_printed_false`). The theorem itself is deferred (item D1).
5. **p. 950, DML1: `θ̂_DML1 = Σ_{k=1}^K(V̂_k'V̂_k)⁻¹(V̂_k'Û_k)`.** The average needs the factor
   `1/K` (`dml1`). As printed, when every fold gives the same estimate `r ≠ 0` the printed
   quantity is `Kr` (`inf_dml_agree`, `inf_dml1_printed_false`).
6. **p. 944, §29.19: "`Γ` is `p × n`".** With `X = Γ'Z + U`, `X` `k × 1`, `Z` `p × 1`, `Γ` is
   `p × k` (`lassoIV` takes `Γ̂ : Matrix p k ℝ`).
7. **p. 946, §29.20: "Figure 28.1(c) shows that the coverage probabilities…".** Figure 28.1 has
   panels (a), (b) (MSE); the coverage plot is Figure 28.2 (narrative; not formalised).
8. **p. 940, "Wager and Ather (2018)"** — Athey. **p. 955, end of the proof of Theorem 29.5:
   "the replacement of `(V̂, Û)` by `(V̂, Û)`"** — of `(V, U)` by `(V̂, Û)`. Typographical.
9. **p. 948, Theorem 29.5: Assumption 29.1 "holds for both `β` and `γ`".** Step 2 applies the
   Lasso to (29.24), whose coefficient is `η = β + γθ`; the rate (29.43) needs the restricted
   eigenvalue condition on the cone of the support of `η` (and `γ`), and (29.26) should bound
   `‖η‖₀ ≤ ‖β‖₀ + ‖γ‖₀`. Recorded only: Theorem 29.5 is deferred (item D1).

## Departures

* **D1 (proposal decision 6).** The high-dimensional asymptotic distribution theory — Theorem
  29.4 (Lasso IV and split-sample Lasso IV), Theorem 29.5 (post-regularisation Lasso; its
  `p → ∞`, sparsity-rate and triangular-array argument is that of the DML family) and Theorem
  29.6 (DML) — is deferred. The deterministic algebra of their proofs is proved: (29.37),
  (29.40), the Schwarz step, (29.41) and the displays after it, and the conditional mean and
  variance step (29.27) (`eq_29_37`, `eq_29_40`, `inf_schwarz`, `eq_29_41`,
  `eq_29_27_moments`).
* **D2 (conditioning).** As in Hansen Chs 4 and 28 (Hayashi Ch 1), statements "conditional on
  `X`" are proved for a fixed regressor matrix and a random error with the stated moments; Theorem
  29.3's Assumption 29.1 is imposed on the given `X` (Hansen's "with probability approaching 1"
  refers to random designs).
* **D3 (Theorem 29.3, errors).** Hansen assumes `e | X ~ N(0, σ²(X))`; we take independent
  errors `eᵢ ~ N(0, σ²(Xᵢ))` and prove the maximal inequality for independent sub-Gaussian errors
  (`rates_column_subgaussian`, `eq_29_30`), the Gaussian case following from
  `rates_gaussian_subgaussian`. The deterministic oracle inequality holds for every Lasso
  minimiser on the event (29.31) (`eq_29_32`, `rates_cone`, `rates_bounds`, `theorem_29_3_det`);
  the probability statement covers any selection of minimisers, measurable or not
  (`theorem_29_3`).
* **D4 (Lasso first-order conditions).** Hansen's "`−2X_j'(Y − Xβ) + λ sgn(β_j) = 0`" is the
  KKT condition only where `β_j ≠ 0`; at `β_j = 0` the correct condition is
  `|2X_j'(Y − Xβ)| ≤ λ` (`LassoKKT`, `lasso_kkt_iff_sign`, `lasso_isLasso_iff_kkt`). The
  Lagrangian equivalence of the penalised and constrained problems is proved in the direction
  "a penalised solution solves the constrained problem with `τ = ‖β̂‖₁`" (`ridge_constrained`,
  `lasso_constrained`).
* **D5 (Theorem 29.1).** Stated for any penalty with `X'X + Λ` invertible and
  `Xᵢ'(X'X + Λ)⁻¹Xᵢ ≠ 1` (`theorem_29_1`), which covers the unpenalised-group case `λ₁ = 0`;
  for `Λ > 0` no condition is needed (`theorem_29_1_posDef`, `ridge_loo_lev_lt_one`).
* **D6 (bagging example).** `E[θ̂_pms] = θ(1 − F₃(c, θ²))` is proved from the Hansen Ch 28
  project's (28.40) (`eq_28_40`, the case `K = 1` of Bock's (28.38)) with `g = 1{u ≥ c}`, using
  that `χ²₃(λ)` has no atoms (`bag_mean_pms`, `bag_bagging`).
* **D7 (scalar normaliser).** The correction of (29.20) is proved for `k = 1` (item 4).
