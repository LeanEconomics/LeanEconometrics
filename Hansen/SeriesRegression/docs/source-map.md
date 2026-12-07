# Source map: Hansen Chapter 20, Series Regression

Bruce E. Hansen, *Econometrics* (Princeton University Press, 2022; manuscript pages), Chapter 20,
pp. 707–745, with Exercises 20.1–20.18. Lean names are relative to `Hansen.SeriesRegression`;
modules are in `HANSeriesRegression/`. Departures and printed errors are in
[corrections](corrections.md).

Reused from dependencies. F4 (`Econometrics.Asymptotics`): `RandomSample`, `lindeberg_clt` (the
book's Theorem 6.4, in `norm_clt`), Slutsky lemmas, `Isop`, `IsOp`, `stochorder_*`, `lambdaMin`.
F1 (`Econometrics.MatrixAlgebra`): `snorm`, `fnorm`, `eq_A_18`, `psdSqrt`,
`idem_projMat_mul_right`. F2: `eq_B_18`. Hansen Ch 2 (`Hansen.ConditionalExpectation`, reached
through Hansen Ch 3): `qXX`, `projCoef`, `mspe`, `theorem_2_9_2`, `theorem_2_9_4`. Hansen Ch 3:
`looCoef`, `looResid`, `theorem_3_7`. Hayashi Ch 1 (reached through Hansen Ch 3): `olsCoef`,
`olsResid`, `leverage`, `eq_1_2_20`, `alg_ols_mul_right`. DynamicProgramming, Miao Ch 11
`NumericalMethods` (reached through `HMFunctionApproximation`): `ni_jackson_lipschitz`,
`ni_jacksonC`, `ni_legendre`, `ni_legendre_orthogonal`, `ni_laguerre`, `ni_laguerre_orthogonal`,
`ni_hermite`, `ni_hermite_orthogonal`. Mathlib: `Polynomial.hermite`, Chebyshev, Weierstrass.
Hansen Ch 19's Theorem 19.7 (`HANNonparametricRegression.theorem_19_7`) is the CV result §20.17
cites; it is stated there for any measurable leave-one-out estimator.

## §§20.1–20.3 Series model, polynomial regression (pp. 707–709) — `Basics`, `SeriesLeastSquares`

| Source | Claim | Lean |
| --- | --- | --- |
| (20.1) | model `Y = m(X) + e`, `E[e | X] = 0` | hypotheses of `theorem_20_6`, `theorem_20_8` (forms: corrections 15) |
| (20.2)–(20.3) | `β_K = E[X_KX_K′]⁻¹E[X_KY] = E[X_KX_K′]⁻¹E[X_Km(X)]` | Ch 2 `projCoef`; `asy_projCoef_Y` |
| (20.4) | `m_K(x) = X_K(x)′β_K` | `seriesFn` |
| (20.5)–(20.6) | least squares `β̂_K`, `m̂_K(x)` | `seriesDesign`, `seriesEst`; `asy_betaHat` |
| §20.2 | power basis, `K = p + 1`; span = polynomials of degree `< K` | `powerBasis`, `basics_powerBasis_dot_eq_eval`, `basics_exists_powerBasis_of_natDegree_lt` |
| §20.3, Figure 20.1 | wage illustration | not formalised (empirical) |

## §20.4 Orthogonal polynomials (pp. 710–711) — `OrthogonalPolynomials`, `SeriesLeastSquares`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 710 | `X*_K = A_KX_K` gives identical estimators | `sls_seriesEst_reparam`, `sls_resid_reparam`, `sls_leverage_reparam`; Legendre `A_K` lower triangular, nonsingular: `orth_legendreMatrix_mulVec`, `orth_legendreMatrix_lowerTriangular`, `orth_legendreMatrix_det_pos` |
| p. 710 | rescaling, sample orthogonalisation (R `poly`) | numerical advice; not formalised |
| p. 710 | Legendre formula = Rodrigues; first four; recurrence; orthogonal on `[−1, 1]` | `orth_legendre`, `orth_legendre_eq_ni`, `orth_legendre_zero`–`_three`, `orth_legendre_recurrence`, `orth_legendre_orthogonal`, `orth_legendre_sq_integral`; also `orth_legendre_abs_le_one`, `orth_legendre_eval_one` |
| pp. 710–711 | Laguerre formula, first four, recurrence, orthogonal for `e^{−x}` | `orth_laguerre`, `orth_laguerre_eval`, `orth_laguerre_zero_one`, `_two`, `_three`, `orth_laguerre_recurrence`, `orth_laguerre_orthogonal` (Miao) |
| p. 711 | Hermite formula (misprinted), first four, recurrence, orthogonal for `N(0, 1)` | `orth_hermite_formula`, `orth_hermite_formula_printed_false` (corrections 2), `orth_hermite_zero`–`_three`, `orth_hermite_recurrence`, `orth_hermite_orthogonal` |
| p. 711 | R `orthopolynom` | software; not formalised |

## §§20.5–20.7 Splines, global/local (pp. 711–715) — `Splines`, `Basics`, `SeriesLeastSquares`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 711 | linear spline, one knot: slopes `β₁`, `β₁ + β₂`, continuous | `linSpline1`, `spline_linear_left`, `spline_linear_right`, `spline_linear_slope_left`, `spline_linear_slope_right`, `spline_linear_continuous` |
| p. 711 | two knots (misprinted indicator) | `spline_two_knot_printed_false`, `spline_two_knot_continuous` (corrections 1) |
| pp. 711–712 | quadratic spline: `m″ = 2β₂`, `2(β₂ + β₃)`, `m′(τ) = β₁ + 2β₂τ` continuous | `quadSpline1`, `spline_quadratic_hasDerivAt`, `spline_quadratic_second_left`, `spline_quadratic_second_right`, `spline_quadratic_deriv_at_knot` |
| p. 711 | splines constrained `C^{p−1}` | `spline_contDiff`, `splapx_truncPow_contDiff` |
| p. 712 | general spline basis, `K = N + p + 1` | `splineBasis`, `truncPow`, `spline_card` |
| p. 712 | knot placement; sieve terminology | discussion; uniform knots `uniformKnots` |
| §20.6, Figure 20.2 | spline illustrations | not formalised (empirical) |
| §20.7, p. 714 | `m̂_K(x) = n⁻¹Σŵ_K(x, Xᵢ)Yᵢ` | `qHatK`, `wHatK`, `sls_equivalent_kernel` |
| §20.7, Figure 20.3 | weight-function shapes | not formalised (numerical figure) |

## §20.8 Approximation theory (pp. 715–717) — `Approximation`, `Jackson`, `SplineApprox`, `Consistency`

| Source | Claim | Lean |
| --- | --- | --- |
| (20.7) | Stone–Weierstrass | `eq_20_7`, `eq_20_7_tendsto` (compact interval) |
| (20.8)–(20.10) | `β*_K`, `r*_K`, `δ*_K` | `deltaStar`, `deltaStar_le`, `basics_exists_le_deltaStar_add` (near-minimisers; `β*_K` itself not needed) |
| Theorem 20.1, polynomials | `δ*_K = o(K^{−α})` | `theorem_20_1_poly` (Jackson's theorem, proved; corrections 11) |
| Theorem 20.1, splines | `o(K^{−α})`, order `s ≥ α`, uniform knots | `theorem_20_1_spline` |
| Theorem 20.1, linear splines | `O(K^{−2})` under `m″` u.c. | `theorem_20_1_linear_spline` |
| p. 716 | splines also approximate derivatives (Schumaker) | not formalised (remark) |
| Definition 20.1, (20.12)–(20.13) | `r_K`, `δ_K² = E r_K²` | `asy_rK`, `asy_deltaSq`, `asy_delta` |
| (20.14) | `δ_K ≤ δ*_K` | `eq_20_14` |
| Theorem 20.2 | `δ_K ≤ δ*_K ≤ o(K^{−α})`; linear spline `O(K^{−2})` | `theorem_20_2`, `theorem_20_2_spline`, `theorem_20_2_linear_spline` |
| p. 717 | weighted approximation (Mhaskar) | citation; not formalised |

## §20.9 Regressor bounds (pp. 717–718) — `RegressorBounds`

| Source | Claim | Lean |
| --- | --- | --- |
| (20.15)–(20.16) | `ζ_K(x)`, `ζ_K` | `zetaSq`, `zeta`, `zetaSup`, `eq_20_16` |
| (20.17) | `X_K′Q_K⁻¹X_K ≤ ζ_K²` | `eq_20_17` |
| p. 717 | invariance to rescaling/rotations | `regb_zetaSq_mulVec`, `regb_zeta_mulVec` |
| — | `(X_K(x)′β)² ≤ ζ_K(x)²β′Qβ`, equality; `E ζ_K(X)² = K`; `ζ_K ≥ 1` with a constant | `regb_christoffel`, `regb_christoffel_eq`, `regb_integral_zetaSq`, `regb_one_le_zeta` |
| Theorem 20.3.1 | `ζ_K = O(K)` for polynomials | `theorem_20_3_poly`, `theorem_20_3_poly_sup`, instance `regb_theorem_20_3_poly_uniform` (corrections 12) |
| Theorem 20.3.2 | `ζ_K = O(K^{1/2})` for splines | not formalised (needs B-spline stability; corrections 12) |
| p. 718 | uniform design: `ζ_K = K` | `regb_zetaSup_powerBasis_uniform` (U[−1, 1]) |
| Figure 20.4 | `ζ_K(x)` plot; `ζ_K = 10`, `7.4` | numerical; the polynomial value `10 = K` is the case `K = 10` of the theorem above |

## §§20.10–20.12 Matrix convergence, consistency, rate (pp. 719–722) — `MatrixConvergence`, `Consistency`

| Source | Claim | Lean |
| --- | --- | --- |
| (20.18) | standardized regressors, `Q̃_K` | `asy_qInvSqrt`, `asy_qHat`, `asy_qTilde` |
| Assumption 20.1 | `λ_min(Q_K) ≥ λ`, `ζ² log K/n → 0` | `asy_Assumption201`, instance `asy_assumption201_legendre` |
| p. 719 | "By Theorem 20.2 ..." | citation slip (corrections 3) |
| Theorem 20.4 | `‖Q̃_K − I‖ →p 0` | `theorem_20_4` under `ζ²K/n → 0` (the book's proof); sharp version not formalised (corrections 13); instance `asy_theorem_20_4_uniform` |
| Theorem 20.5 | (20.20), (20.21) | `theorem_20_5`, `theorem_20_5_lambda`, `asy_theorem_20_5_of_rate` (corrections 14) |
| (20.22) | ISE | `asy_ise` |
| Theorem 20.6 | ISE `= o_p(1)` | `theorem_20_6`, `asy_theorem_20_6_of_rate` |
| Theorem 20.7, (20.24) | ISE `= O_p(δ_K² + K/n)` | `theorem_20_7` (corrections 10) |
| Theorem 20.7, (20.25) | ISE `= O_p(K^{−4} + K/n)` | `theorem_20_7_rate` (polynomials; corrections 17); instance `asy_theorem_20_7_uniform` |
| p. 721 | optimal `K ∼ n^{1/5}`, ISE `O_p(n^{−4/5})`, 15%, ×32 | `asy_optimal_K`, `asy_optimal_rate`, `asy_optimal_K_double`, `asy_optimal_K_mul32` |
| Figure 20.5 | minimisers `K = 2, 3, 4` for `n = 10, 30, 150` | `asy_figure_20_5` |

## §§20.13–20.15 Asymptotic normality, undersmoothing (pp. 721–724) — `Normality`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 721 | `θ = a(m)`, `θ̂ = a_K′β̂`; `a(m_K) = a_K′β` | `norm_linear_functional` |
| p. 722 | `V_K = a_K′Q⁻¹ΩQ⁻¹a_K` | `norm_omegaK`, `norm_VK`, `norm_VK_eq` |
| Assumption 20.2 | conditional UI, `σ² > 0`, `ζ_Kδ_K = o(1)` | `norm_Assumption202` (corrections 15), instance `norm_uniform_instance` |
| Theorem 20.8, (20.26) | asymptotic normality with bias `a(r_K)` | `theorem_20_8`, `theorem_20_8_functional`, `norm_theorem_20_8_of_rate` (corrections 18) |
| Theorem 20.9, (20.27) | regression at a point | `theorem_20_9` |
| p. 724 | homoskedastic `V_K(x) = σ²ζ_K(x)²` | `norm_homoskedastic_V` |
| Theorem 20.10, (20.28) | undersmoothing `nδ*_K² → 0` | `theorem_20_10` (corrections 9) |
| p. 724 | `K ∼ n^{1/4}` sufficient; linear splines (misprint) | corrections 4; `asy_Kn` is `⌊n^{1/4}⌋` in the instances |

## §§20.16–20.20 Residuals, CV, variance, clusters, bands (pp. 725–728) — `SeriesLeastSquares`

| Source | Claim | Lean |
| --- | --- | --- |
| (20.29) | leave-one-out formula | `eq_20_29` (Hansen Ch 3 `theorem_3_7`) |
| (20.30) | `CV(K)` | `cvK`, `eq_20_30` |
| p. 725 | CV approximately unbiased for the IMSE | Hansen Ch 19 `theorem_19_7` (any measurable estimator); not restated |
| (20.31)–(20.33) | conditional variance, HC3 estimator | definitions; the homoskedastic simplification `sls_homoskedastic_variance` |
| p. 726 | `n⁻¹ŵ(x, x)σ² ≃ n⁻¹ζ_K(x)²σ²` | approximation claim; not formalised (the population version is `norm_homoskedastic_V`) |
| §20.19 | cluster estimators, delete-cluster CV | definitions; not formalised (the algebra is Hansen Ch 4/Ch 3) |
| §20.20, Figure 20.7 | pointwise bands | definition; figure not formalised |

## §§20.21–20.25 Uniform approximation, extensions (pp. 728–730)

| Source | Claim | Lean |
| --- | --- | --- |
| §20.21 | strong approximation (BCCK Thm 4.4) | cited; not formalised (empirical-process theory, proposal decision 6) |
| §20.22 | partially linear model | definition; the estimator is OLS on `(X₁, X_{2K})` (Hansen Ch 3 FWL); not restated |
| §20.23 | panel fixed effects series | definition; not formalised |
| §20.24 | tensor bases, `K = 1 + p^d` (misprint) | corrections 5; not formalised |
| §20.25 | additive models, `1 + dp` coefficients | counting remark; not formalised |

## §§20.26–20.30 NPIV (pp. 731–737) — `NPIV`, `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| (20.34)–(20.35) | NPIV model, series structural equation | definitions; Ex 20.8 |
| p. 731 | 2SLS estimator `β̂_{K,L}` | Hansen Ch 12 `tslsData` (definition); not restated |
| (20.36), p. 732 | reduced-form matrix lower triangular, full rank for all `K = L` | `npiv_moment_expand`, `npivGamma`, `npiv_gamma_lowerTriangular`, `npiv_gamma_det`, `npiv_gamma_three` (corrections 6) |
| (20.37)–(20.38) | integral equation | `npivOp`, `NpivClass` |
| Proposition 20.1 | completeness ⇔ identification | `prop_20_1` |
| p. 733 | `sin(x/π)` example (misprint), `R² = 0.75` | `npiv_sin_div_pi_printed_false`, `npiv_sin_pi_null`, `npiv_not_complete`, `npiv_periodic_null`, `npiv_rsq`, `npiv_op_unif` (corrections 7) |
| (20.39) | Horowitz rate; optimal `K ∼ n^{1/(2r+2s+1)}` | `npiv_rate_balance`, `npiv_rate_slower` (the rate itself is cited; not formalised) |
| §20.29, (20.41) | partially linear IV not identified | `npiv_partially_linear_not_identified` |
| §20.30, Table 20.1, Figure 20.8 | Angrist–Lavy | not formalised (empirical) |

## §20.31 Technical proofs (pp. 738–742)

| Source | Claim | Lean |
| --- | --- | --- |
| proof of Thm 20.4 | `E‖Q̃ − I‖_F² ≤ ζ²K/n` | `asy_frobenius_bound`, `asy_qTilde_frobenius`, `asy_sampleMean_sq` |
| proof of Thm 20.5 | eigenvalue bounds | `asy_inv_bound`, `asy_abs_eigenvalue_sub_one_le`, `asy_lambda_sub_one_le`, `asy_lambdaMax_inv` |
| (20.43)–(20.46) | ISE decomposition and bounds | `eq_20_43`, `eq_20_44`, `eq_20_45`, `eq_20_46` (corrections 16) |
| proof of Thm 20.7 | `E[e_K² | X] ≤ r_K² + σ̄²` | `asy_zetaSq_moments` |
| (20.47)–(20.53) | CLT step, Lindeberg (20.51), (20.52) | `norm_clt`, `norm_lind_pt`, `eq_20_52` |
| (20.48), (20.49), (20.54) | remainders `→p 0` | `norm_term_48`, `norm_term_49`, `norm_decomp` |
| (20.55)–(20.57) | bias negligible | `eq_20_56`, `eq_20_57`, `theorem_20_10` |

## §20.32 Exercises (pp. 743–745) — `Exercises`

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 20.1 | marginal effect at `X = 3` is `4` | `exercise_20_1` |
| Exercise 20.2 | non-decreasing ⇔ partial sums `≥ 0` | `exercise_20_2` |
| Exercise 20.3 | concave ⇔ `β₂, β₃, β₄ ≤ 0` | `exercise_20_3` |
| Exercise 20.4 | concave quadratic spline (misprinted `x³`) | `exercise_20_4`, `exercise_20_4_printed_false` (corrections 8) |
| Exercise 20.5 | knot outside the support: `X′X` singular | `exercise_20_5_below`, `exercise_20_5_above` |
| Exercise 20.6 | derivative estimator linear in `β̂`; Theorem 20.8 | `exercise_20_6`, `derivBasis`; (c)–(d) by `theorem_20_8` with `a_K = derivBasis K x` |
| Exercise 20.7 | rescaling `Y`, `X` and CV | `exercise_20_7_y`, `exercise_20_7_x`, `exercise_20_7_argmin` |
| Exercise 20.8 | NPIV approximation error | `exercise_20_8_a`, `exercise_20_8_b`, `exercise_20_8_c` (corrections 19) |
| Exercises 20.9–20.18 | data work | not formalised (empirical) |

## Deferred material

§20.21's strong approximation is empirical-process theory (proposal decision 6, deferred). No other
decision-6 item arises. Open items: Theorem 20.3.2 (splines), Theorem 20.4 under Assumption 20.1.2
(matrix concentration), (20.25) for splines.
