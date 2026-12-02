# Source map: Hansen Chapter 3

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 3,
The Algebra of Least Squares, pp. 61–97, with Exercises 3.1–3.26. Lean names are relative to
`Hansen.LeastSquaresAlgebra`; modules are in `HANLeastSquaresAlgebra/`. Departures and printed
errors are in [corrections](corrections.md).

Reused from dependencies. Hayashi Chapter 1 (`Hayashi.FiniteSampleOLS`, `HAYFiniteSampleOLS`):
`olsCoef`, `olsResid`, `fitted`, `ssr`, `leverage`, `rsq`, `tss`, `sampleMean`, `oneCol`,
`centering`, the normal equations `eq_1_2_3`, the minimisation `eq_1_2_1`, `alg_ols_unique_min`,
`eq_1_2_6` (`X'X = Σ XᵢXᵢ'`), `eq_1_2_15`, `eq_1_2_17`, `alg_rsq_bounds`, leverage `eq_1_2_20`,
`eq_1_2_21`, the leave-one-out formula `eq_1_2_19`, reparametrisation `alg_ols_mul_right`, and
Frisch–Waugh `fwl`, `fwl_coef_y`, `fwl_demeaned`, `fwl_centering_props`. F1
(`Econometrics.MatrixAlgebra`, `EMFMatrixAlgebra`): `projMat`, `annMat` and the `idem_*`
projection API, `basic_det_add_smul_vecMulVec`, `basic_sherman_morrison`, `linsys_unique`.
Chapter 2 (`Hansen.ConditionalExpectation`, `HANConditionalExpectation`): `qXX`, `qXY`, `mspe`,
`IsLinearProjCoef`, `projCoef`, `Assumption21`, `theorem_2_9_2`. "Corollary of X" means the Hansen
form is stated here with the proof X.

## §§3.1–3.3 Samples and moment estimators (pp. 61–63) — `Moments`

| Source | Claim | Lean |
| --- | --- | --- |
| §3.1 | introduction | narrative; not formalised |
| (3.1)–(3.4) | projection coefficient `β = E[XX']⁻¹E[XY]`, `S(β)` | Chapter 2 (`projCoef`, `mspe`, `theorem_2_9_2`) |
| Assumption 3.1, p. 61 | identically distributed observations | `Assumption31`; instance `mom_assumption31_instance` |
| p. 62 | population vs sample; empirical distribution | `empMeasure`, `mom_integral_emp` |
| (3.5), p. 62 | `μ̂ = Ȳ` is the expectation under the empirical distribution | `eq_3_5` |
| p. 63 | moment estimator `μ̂ = n⁻¹ Σ h(Yᵢ)` | `momentEst`, `mom_momentEst_eq_integral` |
| p. 63 | plug-in estimator `β̂ = g(μ̂)`; `σ̂² = μ̂₂ − μ̂₁²` | `mom_variance_plugin` |

## §§3.4–3.7 The least squares estimator (pp. 63–70) — `Moments`

| Source | Claim | Lean |
| --- | --- | --- |
| (3.6), p. 63 | `Ŝ(β) = n⁻¹ SSE(β)`, moment estimator of `S(β)` | `sse`, `sHat`, `eq_3_6`, `mom_sse_eq_ssr` |
| Definition 3.1, p. 64 | `β̂ = argmin Ŝ(β)` | `IsLSEstimator`; equivalently argmin of `SSE`: `mom_isLSEstimator_iff_sse` |
| p. 64 | one regressor: `SSE(β) = ΣY² − 2βΣXY + β²ΣX²` | `mom_sse_one` |
| p. 64 | minimiser of `a − 2bx + cx²` is `b/c` | `mom_quadratic_min` |
| (3.7), p. 64 | `β̂ = ΣXᵢYᵢ/ΣXᵢ²` when `ΣXᵢ² > 0` | `eq_3_7` |
| (3.8), p. 64 | intercept-only: `β̂ = Ȳ` | `eq_3_8` (corollary of Hayashi `fwl_ols_oneCol`) |
| Figures 3.1–3.3 | | not formalised (figures) |
| p. 65 | `SSE(β) = ΣY² − 2β'ΣXY + β'ΣXX'β` | `mom_sse_expand` |
| (3.9) | first-order condition | gradient: Hayashi `eq_1_2_3_grad`; the system `eq_3_10` |
| (3.10) | normal equations `ΣXᵢXᵢ'β̂ = ΣXᵢYᵢ` | `eq_3_10` |
| (3.11) | `β̂ = (ΣXᵢXᵢ')⁻¹ΣXᵢYᵢ` | `theorem_3_1`; Hayashi `olsCoef`, `eq_1_2_6` |
| p. 67 | Hessian `2ΣXᵢXᵢ' ≥ 0`; unique minimiser if `> 0` | `mom_hessian_posSemidef`, `theorem_3_1` |
| p. 67–68 | `β̂ = Q̂_XX⁻¹Q̂_XY` identical with (3.11) | `mom_qXX_emp`, `mom_qXY_emp`, `eq_3_11_moment` |
| p. 68 | invertible iff positive definite | `mom_gram_invertible_iff_posDef` |
| Theorem 3.1, p. 68 | `ΣXᵢXᵢ' > 0` ⇒ `β̂` unique and equal to (3.11) | `theorem_3_1`; as Chapter 2's projection under the empirical distribution: `mom_theorem_3_1_projection` (with `mom_assumption21_emp`) |
| p. 68 box | Legendre | narrative; not formalised |
| §3.7, Table 3.1, p. 69 | column sums | `mom_table_3_1_sums` (corrections, item 7) |
| §3.7, p. 70 | `β̂ = (0.155, 0.698)'` from the printed sums | `mom_table_3_1_coef` (corrections, item 7) |
| (3.12)–(3.13), p. 70 | estimated equations, predictions | not formalised (empirical) |

## §§3.8–3.10 Residuals, demeaned regressors, matrix notation (pp. 70–73) — `Residuals`

| Source | Claim | Lean |
| --- | --- | --- |
| (3.14)–(3.15) | `Ŷᵢ = Xᵢ'β̂`, `êᵢ = Yᵢ − Ŷᵢ`, `Yᵢ = Xᵢ'β̂ + êᵢ` | `eq_3_15` |
| (3.16) | `ΣXᵢêᵢ = 0` | `eq_3_16` |
| (3.17) | with a constant, `n⁻¹Σêᵢ = 0` | `eq_3_17` |
| §3.9, p. 71 | `α̂ = Ȳ − X̄'β̂` | `res_intercept` (`colMeans`) |
| (3.18) | demeaned formula, both lines | `eq_3_18` (with `res_sum_sub_colMeans`, `res_sum_sub_mean`) |
| (3.19), p. 72 | `Y = Xβ + e`; `ΣXᵢXᵢ' = X'X`, `ΣXᵢYᵢ = X'Y`; `SSE = (Y − Xβ)'(Y − Xβ)` | Hayashi `eq_1_2_6`; `mom_sse_eq_ssr` |
| Theorem 3.2, p. 73 | `β̂ = (X'X)⁻¹X'Y`, `ê = Y − Xβ̂`, `X'ê = 0` | `theorem_3_2` |
| p. 73 box | early use of matrices | narrative; not formalised |

## §§3.11–3.12 Projection and annihilator matrices (pp. 73–75) — `Residuals`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 73 | `P = X(X'X)⁻¹X'` | F1 `projMat` |
| p. 73 | `PX = X`; `PZ = Z` for `Z = XΓ`; `PX₁ = X₁` | `res_projMat_mul_range`; `exercise_3_7` |
| p. 73 | `PY = Ŷ` (hat matrix) | `res_projMat_fitted` |
| p. 73 | `X = 1ₙ`: `P = n⁻¹1ₙ1ₙ'`, `PY = 1ₙȲ` | `res_projMat_oneCol` |
| Theorem 3.3.1–3.3.6, p. 74 | `P` symmetric, idempotent, `tr P = k`, eigenvalues, `k` ones and `n − k` zeros, `rank P = k` | corrected `theorem_3_3` (rank `k`; F1 `idem_projMat_*`, `idem_rank_eq_trace`); `res_theorem_3_3_part4`; `theorem_3_3_printed_false_rank`, `theorem_3_3_part4_printed_false` (corrections, items 1–2) |
| p. 74 | the proof | F1 `idem_projMat_transpose`, `idem_projMat_idempotent`, `idem_trace_projMat`, `idem_eigenvalues`, `idem_rank_projMat` |
| p. 74 | `M = Iₙ − P` | F1 `annMat` |
| (3.21) | `MX = 0`; `MZ = 0` for `Z` in the range; `MP = 0`; `M` symmetric idempotent | `eq_3_21` |
| (3.22) | `tr M = n − k`; `rank M = n − k` | `eq_3_22` |
| (3.23) | `MY = ê` | `eq_3_23` |
| p. 75 | `X = 1ₙ`: `MY = Y − 1ₙȲ` | `res_annMat_oneCol` |
| (3.24) | `ê = Me` | `eq_3_24` |

## §§3.13–3.15 Error variance, analysis of variance, projections (pp. 75–77) — `Residuals`

| Source | Claim | Lean |
| --- | --- | --- |
| (3.25) | `σ̃² = n⁻¹Σeᵢ²` | `sigmaTilde2` |
| (3.26)–(3.27) | `σ̂² = n⁻¹Σêᵢ² = n⁻¹ê'ê` | `sigmaHat2`, `res_sigmaHat2_sum` |
| (3.28) | `σ̂² = n⁻¹e'Me` | `eq_3_28` |
| p. 76 | `σ̃² − σ̂² = n⁻¹e'Pe ≥ 0` | `res_sigmaTilde2_sub_sigmaHat2` |
| (3.29) | `Y = PY + MY = Ŷ + ê` | `eq_3_29` |
| (3.30) | `Ŷ'ê = Y'PMY = 0` | `eq_3_30` |
| p. 76 | `Y'Y = Ŷ'Ŷ + ê'ê`, `ΣYᵢ² = ΣŶᵢ² + Σêᵢ²` | `res_anova` (Hayashi `eq_1_2_15`) |
| p. 76 | with a constant: `(Ŷ − 1ₙȲ)'ê = 0`, ANOVA formula | `res_anova_centred` (Hayashi `eq_1_2_17`) |
| p. 76 | `R²`: the two forms agree | `res_rsq_two_forms` (Hayashi `rsq`, `alg_rsq_bounds`) |
| p. 76 | `R²` increases when regressors are added | `exercise_3_16` |
| §3.15, p. 77 | `Ŷ` lies in `R(X)`, is the closest point of `R(X)` to `Y`; `ê ⟂ R(X)` | `res_projection_closest` |
| Figure 3.4 | | not formalised (figure) |

## §§3.16–3.18 Regression components and residual regression (pp. 77–81) — `Partitioned`

| Source | Claim | Lean |
| --- | --- | --- |
| (3.31)–(3.32) | `Y = X₁β̂₁ + X₂β̂₂ + ê` | `eq_3_32` |
| (3.33)–(3.34) | joint minimisation = concentrated minimisation | `eq_3_34` |
| p. 78 | inner problem: regression of `Y − X₁β₁` on `X₂`, minimum `(Y − X₁β₁)'M₂(Y − X₁β₁)` | `eq_3_34` (parts 1–2) |
| (3.35)–(3.36) | annihilators `M₂`, `M₁` | F1 `annMat` |
| p. 78 | `β̂₁ = argmin (Y − X₁β₁)'M₂(Y − X₁β₁) = (X₁'M₂X₁)⁻¹X₁'M₂Y` | `eq_3_34` (part 3), `theorem_3_4` |
| Theorem 3.4, (3.37)–(3.38), p. 79 | `β̂₁ = (X₁'M₂X₁)⁻¹X₁'M₂Y`, `β̂₂ = (X₂'M₁X₂)⁻¹X₂'M₁Y` | `theorem_3_4` (with `prt_coef_inr`, `prt_ols_swap`, `prt_swap_det`, `prt_gram_blocks`) |
| §3.17, (3.39), pp. 79–80 | partitioned inverse; `Q̂₁₁·₂ = n⁻¹X₁'M₂X₁`, `Q̂₁Y·₂ = n⁻¹X₁'M₂Y`, `Q̂₂₂·₁`, `Q̂₂Y·₁`; `β̂ = (Q̂₁₁·₂⁻¹Q̂₁Y·₂, Q̂₂₂·₁⁻¹Q̂₂Y·₁)` | `eq_3_39` (with `prt_schur`, `prt_inv_smul`); the inverse formula itself F1 `eq_A_3`; label slip: corrections, item 4 |
| §3.18, p. 80 | `β̂₂ = (X̃₂'X̃₂)⁻¹X̃₂'ẽ₁` | `theorem_3_5` |
| Theorem 3.5, p. 80 | Frisch–Waugh–Lovell, steps 1–3 | `theorem_3_5` (corollary of Hayashi `fwl`) |
| p. 81 | demeaning as an application of FWL; (3.18) | `eq_3_18` (Hayashi `fwl_demeaned`) |
| p. 81 box | Frisch | narrative; not formalised |

## §§3.19–3.21 Leverage, leave-one-out, influence (pp. 81–86) — `Leverage`

| Source | Claim | Lean |
| --- | --- | --- |
| (3.40) | `hᵢᵢ = Xᵢ'(X'X)⁻¹Xᵢ`, the diagonal of `P` | Hayashi `leverage`, `eq_1_2_20` |
| Theorem 3.6.1, p. 82 | `0 ≤ hᵢᵢ ≤ 1` | `theorem_3_6` (Hayashi `eq_1_2_21`) |
| Theorem 3.6.2 | `hᵢᵢ ≥ 1/n` with an intercept | `theorem_3_6` (new: `lev_leverage_eq_sum_sq`, `lev_sum_projMat_col`; corrections, item 9) |
| Theorem 3.6.3 | `Σhᵢᵢ = k` | `theorem_3_6` (Hayashi `eq_1_2_21`) |
| (3.41) | `h̄ = max hᵢᵢ` | `hBar`; `k/n ≤ h̄ ≤ 1`: `lev_hBar_bounds` |
| p. 82 | complete balance `hᵢᵢ = h̄ = k/n` | `lev_balanced` |
| p. 82 | a dummy equal to one for a single observation gives `h̄ = 1` | `lev_single_dummy` (also `êᵢ = 0`) |
| p. 82 | balanced orthogonal dummies; leverage of the CPS regressions | not formalised (informal example; empirical) |
| p. 82 | proof of Theorem 3.6 | see corrections, item 9 |
| (3.42), p. 83 | `β̂₍₋ᵢ₎` in three forms | `looCoef`, `eq_3_42` (with `lev_loo_moments`) |
| p. 83 | `Ỹᵢ = Xᵢ'β̂₍₋ᵢ₎`, `ẽᵢ = Yᵢ − Ỹᵢ` | `looResid` |
| p. 83 (implicit) | `β̂₍₋ᵢ₎` exists iff `hᵢᵢ < 1` | `lev_det_loo`, `lev_loo_rank_iff` |
| Theorem 3.7, (3.43)–(3.44), p. 83 | `β̂₍₋ᵢ₎ = β̂ − (X'X)⁻¹Xᵢẽᵢ`, `ẽᵢ = (1 − hᵢᵢ)⁻¹êᵢ` | corrected `theorem_3_7` (Hayashi `eq_1_2_19`); `theorem_3_7_printed_false` (corrections, item 3) |
| (3.45), p. 84 | `ẽ = M*ê`, `M* = (Iₙ − diag hᵢᵢ)⁻¹` | `eq_3_45` |
| (3.46), p. 84 | `σ̃² = n⁻¹Σẽᵢ² = n⁻¹Σ(1 − hᵢᵢ)⁻²êᵢ²` | `looSigma2`, `eq_3_46` |
| (3.47), p. 84 | proof of Theorem 3.7 | `theorem_3_7` |
| §3.21, Figure 3.5 | simulated outlier | not formalised (simulation, figure) |
| (3.48), p. 84 | `β̂ − β̂₍₋ᵢ₎ = (X'X)⁻¹Xᵢẽᵢ` | `eq_3_48` |
| p. 85 | `Ŷᵢ − Ỹᵢ = hᵢᵢẽᵢ` | `lev_fitted_sub_loo` |
| p. 86 | `Influence = max |Ŷᵢ − Ỹᵢ| = max |hᵢᵢẽᵢ|` | `lev_influence` |
| p. 85–86 | DFBETA, DFITS, Cook's distance; data cleaning; (3.49) | not formalised (discussion; empirical) |

## §§3.22–3.25 Data, computation, collinearity, programming (pp. 87–93) — `Leverage`

| Source | Claim | Lean |
| --- | --- | --- |
| §3.22 | CPS data set | not formalised (data) |
| §3.23 | human computers | not formalised (history) |
| (3.50)–(3.51), p. 87 | `Aβ̂ = c` and `β̂ = A⁻¹c` algebraically identical | `eq_3_50_3_51` (F1 `linsys_unique`) |
| p. 88 | Gauss–Jordan, QR, Cholesky in software | not formalised (numerical algorithms); the algebra is F1 `linsys_qr`, `linsys_cholesky`, `linsys_row_ops` |
| §3.24, p. 88 | `X'X` singular iff the regressors are linearly dependent | `lev_collinear_iff` |
| §3.24, cases 1–6 | same regressor twice; dummy and its square; dummy without variation / zero interaction; more regressors than observations | `lev_collinear_repeated`, `lev_dummy_sq`, `lev_collinear_zero_col`, `lev_collinear_wide`; case 2 (exact linear combination) is `lev_collinear_iff` |
| p. 89 | reciprocal condition number `C = λ_min/λ_max`; `C = 0` iff singular | not formalised separately (definition; a symmetric matrix is singular iff an eigenvalue is zero: F1 `theorem_A_2_3`); numerical discussion not formalised; `X'X = nIₙ` slip: corrections, item 5 |
| §3.25 | Stata, R and MATLAB programs | not formalised (software) |

## §3.26 Exercises (pp. 93–97) — `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 3.1 | `ĝₙ(μ̂, σ̂²) = 0` gives the sample mean and variance | `exercise_3_1` |
| Exercise 3.2 | `Z = XC`: `β̃ = C⁻¹β̂`, same residuals | `exercise_3_2` (Hayashi `alg_ols_mul_right`) |
| Exercise 3.3 | `X'ê = 0` | `exercise_3_3` |
| Exercise 3.4 | `X₂'ê = 0` | `exercise_3_4` |
| Exercise 3.5 | regression of `ê` on `X` gives `0` | `exercise_3_5` |
| Exercise 3.6 | regression of `Ŷ` on `X` gives `β̂` | `exercise_3_6` |
| Exercise 3.7 | `PX₁ = X₁`, `MX₁ = 0` | `exercise_3_7` |
| Exercise 3.8 | `MM = M` | `exercise_3_8` (F1 `idem_annMat_idempotent`) |
| Exercise 3.9 | `tr M = n − k` | `exercise_3_9` (F1 `idem_trace_annMat`) |
| Exercise 3.10 | `X₁'X₂ = 0` ⇒ `P = P₁ + P₂` | `exercise_3_10` |
| Exercise 3.11 | with a constant, `n⁻¹ΣŶᵢ = Ȳ` | `exercise_3_11` |
| Exercise 3.12 | (3.52) not estimable; (a) (3.53) ≡ (3.54), `μ̂ = α̂₂`, `φ̂ = α̂₁ − α̂₂`; (b) `1ₙ'D₁ = n₁`, `1ₙ'D₂ = n₂` | `exercise_3_12` (`ex312X52`, `ex312X53`, `ex312X54`, `ex312C`, `ex312_det53`, `ex312_det54`) |
| Exercise 3.13(a) | `γ̂₁ = Ȳ₁`, `γ̂₂ = Ȳ₂` | `exercise_3_13_a` (`groupMeans`, `groupDemean`) |
| Exercise 3.13(b)–(c) | `Y*`, `X*` are within-group demeaned (residuals on the dummies); `β̃ = β̂` | `exercise_3_13_bc` |
| Exercise 3.14 | recursive OLS update | `exercise_3_14` (F1 `basic_sherman_morrison`) |
| Exercise 3.15 | `R² = corr(Y, Ŷ)²` | `sampleCorr`, `exercise_3_15` |
| Exercise 3.16 | `R₂² ≥ R₁²`; equality iff `β̂₂ = 0` | `exercise_3_16` |
| Exercise 3.17 | `σ̃² ≥ σ̂²`; equality iff `êᵢ = 0` whenever `hᵢᵢ > 0` | `exercise_3_17` |
| Exercise 3.18 | `β̂₍₋ᵢ₎ = β̂` iff `êᵢ = 0` or `Xᵢ = 0` | `exercise_3_18` |
| Exercise 3.19 | intercept-only: `ẽᵢ = (n/(n − 1))(Yᵢ − Ȳ)` | `exercise_3_19` |
| Exercise 3.20 | `σ̂²₍₋ᵢ₎ = (n/(n − 1))σ̂² − êᵢ²/((n − 1)(1 − hᵢᵢ))` | `exercise_3_20` (with `ex_projMat_apply`) |
| Exercise 3.21 | one-at-a-time = joint iff `ΣX₁ᵢX₂ᵢ = 0` or `β̂ = 0` | `exercise_3_21` (`ex321X`) |
| Exercise 3.22 | `β̃₂ = β̂₂`? No in general; yes if `X₁'X₂ = 0` | `exercise_3_22_counterexample`, `exercise_3_22` |
| Exercise 3.23 | `Z = [X₁, X₂ − X₁]`: `σ̃² = σ̂²` | `exercise_3_23` (`exC`) |
| Exercise 3.24 | empirical; analytic content: FWL slope and SSE agree | `exercise_3_24`; the estimates not formalised (empirical) |
| Exercise 3.25 | empirical; (a), (b), (c), (f) are zero by the normal equations | `exercise_3_25`; the numbers not formalised (empirical) |
| Exercise 3.26 | software comparison | not formalised (empirical) |

Deferred under proposal decision 6: none of the decision-6 items occurs in this chapter.
